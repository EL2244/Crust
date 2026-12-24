import Glaze.Finer.Game.Proof.Generated.WireSealsFollowsDefs
-- A copy of `Glaze.Game.Proof.Generated.WireSealsFollowsTwo` for cells of 11 bits and more signers.
/-! # Step 2: the seeds go out under pads -/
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

namespace Two
/-- One send. -/
def one (v : Entries Γ.ρ) (x : PieceSet Γ.ρ → B32) (y : PieceSet Γ.ρ × Party Γ.ρ) : Calls₅ Γ Unit :=
  if Deals i y.1 ∧ y.2 ∉ y.1.1 then ask₅ (.send v y.1 y.2 (x y.1)) else pure ()
theorem sends_eq (v x) : sends i v x = across (one i v x) := rfl
/-- The mail after the sends to the places that `S` names. -/
def posted (v : Entries Γ.ρ) (x : PieceSet Γ.ρ → B32) (S : PieceSet Γ.ρ × Party Γ.ρ → Prop) (M : Entries Γ.ρ × PieceSet Γ.ρ × Party Γ.ρ → Option B32)
    (y : Entries Γ.ρ × PieceSet Γ.ρ × Party Γ.ρ) : Option B32 := if y.1 = v ∧ Deals i y.2.1 ∧ y.2.2 ∉ y.2.1.1 ∧ S y.2 then some (x y.2.1) else M y
theorem hosted_each (v x) {m : ℕ} (f : Fin m → PieceSet Γ.ρ × Party Γ.ρ) (d : Desk π test) : ∃ o,
    (each m fun k => one i v x (f k)).serve (hosted C z i) d =
      pure (fun _ => (), { d.setBoard { d.board with mail := posted i v x (· ∈ Set.range f) d.board.mail } with odd := o }) := by
  induction m generalizing d with
  | zero =>
    refine ⟨d.odd, ?_⟩
    have : posted i v x (· ∈ Set.range f) d.board.mail = d.board.mail := funext fun y => by simp [posted]
    rw [this]; rfl
  | succ m ih =>
    obtain ⟨o, e⟩ : ∃ o, (one i v x (f 0)).serve (hosted C z i) d =
        pure ((), { d.setBoard { d.board with mail := posted i v x (· = f 0) d.board.mail } with odd := o }) := by
      unfold one
      split_ifs with h
      · refine ⟨d.odd ∨ d.dealt (v, f 0) ≠ none, ?_⟩
        have : posted i v x (· = f 0) d.board.mail = update d.board.mail (v, f 0) (some (x (f 0).1)) := funext fun y => by
          by_cases q : y = (v, f 0)
          · subst q; simp [posted, h]
          · rw [update_of_ne q, posted, if_neg fun a => q (Prod.ext a.1 a.2.2.2)]
        rw [this, ask₅, serve_call]
        simp only [hosted, hosting, Desk.ideal, board, via_map, via_pure, map_pure]
        rw [if_pos ⟨i, rfl, h.1⟩]; rfl
      · refine ⟨d.odd, ?_⟩
        have : posted i v x (· = f 0) d.board.mail = d.board.mail := funext fun y => by
          rw [posted, if_neg]; rintro ⟨-, a, b, c⟩; exact h (c ▸ ⟨a, b⟩)
        rw [this]; rfl
    rw [each_succ, serve_seq, e, pure_bind, serve_seq]
    obtain ⟨o', e'⟩ := ih (fun k => f k.succ) { d.setBoard { d.board with mail := posted i v x (· = f 0) d.board.mail } with odd := o }
    refine ⟨o', ?_⟩
    have : posted i v x (· ∈ Set.range f) d.board.mail = posted i v x (· ∈ Set.range fun k : Fin m => f k.succ) (posted i v x (· = f 0) d.board.mail) :=
      funext fun y => by
        simp only [posted, Set.mem_range, Fin.exists_fin_succ, eq_comm (a := y.2)]
        split_ifs <;> first | rfl | tauto
    rw [e', pure_bind, this]; rfl
theorem hosted_sends (v x) (d : Desk π test) : ∃ o, (sends i v x).serve (hosted C z i) d =
    pure (fun _ => (), { d.setBoard { d.board with mail := posted i v x (fun _ => True) d.board.mail } with odd := o }) := by
  obtain ⟨o, e⟩ := hosted_each C z i v x (Fintype.equivFin _).symm d
  refine ⟨o, ?_⟩
  rw [sends_eq, across, serve_map, e]
  simp only [(Fintype.equivFin _).symm.surjective.range_eq, Set.mem_univ]; rfl
theorem below_each (keys es sigs v x) {T} (σ : PieceSet Γ.ρ × Party Γ.ρ → B32) {m : ℕ} (f : Fin m → PieceSet Γ.ρ × Party Γ.ρ) (w : Wire π) (s)
    (h : ∀ y, Deals i y.1 → y.2 ∉ y.1.1 → y.2 ≠ i → ∃ a, Gives T (do padAt (← linkKey i v y.2 w) y.1) a ∧ x y.1 + a = σ y) :
    Gives T ((each m fun k => one i v x (f k)).serve (below C z i keys es sigs) (w, s)) (fun _ => (), { w with
      kept U := if Deals i U ∧ (U, i) ∈ Set.range f then x U else w.kept U
      sealed y := if (Deals i y.1 ∧ y.2 ∉ y.1.1 ∧ y.2 ≠ i) ∧ y ∈ Set.range f then σ y else w.sealed y }, s) := by
  induction m generalizing w with
  | zero => simp only [Set.range_eq_empty, Set.mem_empty_iff_false, and_false, if_false]; exact congrArg (·, w, s) (funext fun k => k.elim0)
  | succ m ih =>
    have e : Gives T ((one i v x (f 0)).serve (below C z i keys es sigs) (w, s)) ((), { w with
        kept U := if Deals i U ∧ (U, i) = f 0 then x U else w.kept U
        sealed y := if (Deals i y.1 ∧ y.2 ∉ y.1.1 ∧ y.2 ≠ i) ∧ y = f 0 then σ y else w.sealed y }, s) := by
      generalize f 0 = y
      rcases y with ⟨U, l⟩
      unfold one
      split_ifs with c
      · rw [ask₅, serve_call]; simp only [below]
        split_ifs with q
        · subst q
          refine congrArg (fun w => ((), w, s)) ?_
          congr 1
          · funext U'; by_cases a : U' = U
            · subst a; simp [c.1]
            · simp [a]
          · funext y; rw [if_neg]; rintro ⟨a, rfl⟩; exact a.2.2 rfl
        · obtain ⟨a, g, e⟩ := h (U, l) c.1 c.2 q
          convert g.map _ using 4
          · funext U'; rw [if_neg]; rintro ⟨-, a⟩; cases a; exact q rfl
          · funext y; by_cases a : y = (U, l)
            · subst a; simp [c.1, c.2, q, e]
            · simp [a]
      · refine congrArg (fun w => ((), w, s)) ?_
        have a : (fun U' => if Deals i U' ∧ (U', i) = (U, l) then x U' else w.kept U') = w.kept := by
          funext U'; rw [if_neg]; rintro ⟨a, b⟩; cases b; exact c ⟨a, Deals.notMem a⟩
        have b : (fun y => if (Deals i y.1 ∧ y.2 ∉ y.1.1 ∧ y.2 ≠ i) ∧ y = (U, l) then σ y else w.sealed y) = w.sealed := by
          funext y; rw [if_neg]; rintro ⟨a, rfl⟩; exact c ⟨a.1, a.2.1⟩
        rw [a, b]
    rw [each_succ, serve_seq]
    refine e.bind ?_
    rw [serve_seq]
    refine (ih (fun k => f k.succ) { w with
        kept U := if Deals i U ∧ (U, i) = f 0 then x U else w.kept U
        sealed y := if (Deals i y.1 ∧ y.2 ∉ y.1.1 ∧ y.2 ≠ i) ∧ y = f 0 then σ y else w.sealed y } h).bind ?_
    refine congrArg₂ (fun a w => (a, w, s)) (funext fun _ => rfl) ?_
    congr 1
    · funext U; simp only [Set.mem_range, Fin.exists_fin_succ, eq_comm (b := (U, i))]; split_ifs <;> first | rfl | tauto
    · funext y; simp only [Set.mem_range, Fin.exists_fin_succ, eq_comm (b := y)]; split_ifs <;> first | rfl | tauto
theorem below_sends (keys es sigs v x) {T} (σ : PieceSet Γ.ρ × Party Γ.ρ → B32) (w : Wire π) (s) (h₀ : w.sealed = 0)
    (h : ∀ y, Deals i y.1 → y.2 ∉ y.1.1 → y.2 ≠ i → ∃ a, Gives T (do padAt (← linkKey i v y.2 w) y.1) a ∧ x y.1 + a = σ y)
    (h' : ∀ y, ¬ Deals i y.1 ∨ y.2 ∈ y.1.1 ∨ y.2 = i → σ y = 0) :
    Gives T ((sends i v x).serve (below C z i keys es sigs) (w, s))
      (fun _ => (), { w with kept U := if Deals i U then x U else w.kept U, sealed := σ }, s) := by
  have := (below_each C z i keys es sigs v x σ (Fintype.equivFin _).symm w s h).map
    fun r => (r.1 ∘ Fintype.equivFin (PieceSet Γ.ρ × Party Γ.ρ), r.2)
  rw [sends_eq, across, serve_map]
  simp only [(Fintype.equivFin _).symm.surjective.range_eq, Set.mem_univ, and_true] at this
  have e : (fun y => if Deals i y.1 ∧ y.2 ∉ y.1.1 ∧ y.2 ≠ i then σ y else w.sealed y) = σ := funext fun y => by
    split_ifs with a
    · rfl
    · rw [h₀, h' y (by by_contra q; push Not at q; exact a q)]; rfl
  rw [e] at this; exact this
/-- The places of seeds for other honest parties. -/
def Spot (ok : Prop) (x : PieceSet Γ.ρ × Party Γ.ρ) : Prop := ok ∧ Deals i x.1 ∧ x.2 ∉ x.1.1 ∧ x.2 ≠ i ∧ x.2 ∉ C
def sealing (v : Entries Γ.ρ) (d : Desk π test) (ok : Prop) (p : PieceSet Γ.ρ × Party Γ.ρ → B32) (x : PieceSet Γ.ρ × Party Γ.ρ) : OnChan Γ B32 :=
  if ¬ Deals i x.1 ∨ x.2 ∈ x.1.1 ∨ x.2 = i then pure 0 else if x.2 ∈ C then pure ((d.board.mail (v, x)).getD 0 + p x) else
    if 0 < 2 ∧ ok then ((d.board.mail (v, x)).getD 0 + ·) <$> ask (.hid (named v i x.2) (some x.1)) else sample (Common.unif B32)
def noted (v : Entries Γ.ρ) (d : Desk π test) (ok : Prop) (sealed : PieceSet Γ.ρ × Party Γ.ρ → B32) : Desk π test :=
  { d with dealt y := if y.1 = v ∧ Spot C i ok y.2 then some (sealed y.2) else d.dealt y }.flag
    (∃ x, Spot C i ok x ∧ (d.dealt (v, x) ≠ none ∨ d.board.mail (v, x) = none ∨ ¬ Hidden C z (named v i x.2)))
def rest (v : Entries Γ.ρ) (d : Desk π test) : On₆ Γ (Reply₆ π × Desk π test) := do
  let ok := ∃ r ∈ ((d.game.state i).1 run).1, r.dealt
  let p ← (d.pads C v i fun x => Deals i x.1 ∧ x.2 ∉ x.1.1).via (tr C z)
  let sealed ← (across (sealing C i v d ok p)).via (tr C z)
  (acting C n Qr 0 z i run (.inr (.seal (fun _ => [], sealed))) [] (noted C z i v d ok sealed)).via (tr C z)
theorem dealing_via (v) (d : Desk π test) : (dealing C n Qr 0 z i run v d).via (tr C z) =
    (step₅ test i run (.inr (.next v)) (d.game.state i)).serve (hosted C z i) d >>= fun r => rest C n Qr z i run v (after i run (.inr (.next v)) d r) := by
  unfold dealing
  rw [via_bind, play_via, bind_map_left]
  refine bind_congr fun r => ?_
  simp only [via_bind, rest]
  refine bind_congr fun p => ?_
  congr! 3
  · funext x; unfold sealing; congr!
  · unfold noted Spot; congr!
/-- The input `seal` ends a run that has not dealt. -/
theorem acting_halt (tag) (d : Desk π test) (h : ((d.game.state i).1 run).1.filter (·.dealt) = none) :
    (acting C n Qr 0 z i run (.inr (.seal tag)) [] d).via (tr C z) = pure (((.quiet, none), []),
      { after i run (.inr (.seal tag)) d (halted test run (d.game.state i), d) with view := update d.view (i, run) none }) := by
  rw [acting_via, step_seal, h]; rfl
variable {C z i run} {st : Party Γ.ρ → Inner₆ π test} {g : Register π} {b : List (Party Γ.ρ × Bytes)} {d d' : Desk π test}
theorem tied_halt (h : Tied C z st g b d) (hi : i ∉ C) (w : Wire π) (state : d'.game.state = update d.game.state i (halted test run (st i).1).2)
    (count : d'.count = d.count) (reg : d'.register = { d.register with fixed := True }) (coins : d'.board.coins = d.board.coins)
    (signed : ∀ l ∉ C, d'.board.signed l = d.board.signed l) (first : d'.first = d.first) (mail : d'.board.mail = d.board.mail) :
    Tied C z (update st i ((halted test run (st i).1).2, update (st i).2.1 run w, (st i).2.2)) { g with fixed := True } b d' := by
  refine h.step (run := run) state (fun run' e => ⟨by simp [halted, ended, e], update_of_ne e ..⟩) hi (by rw [count, h.count i hi, update_eq_self])
    (by rw [reg]; exact h.keys) (by rw [reg]) (by rw [reg]; exact h.live) (h.coins.trans coins.symm) (fun l hl x => by rw [signed l hl, h.signed l hl])
    (fun _ _ => by rw [first]) (fun _ _ _ _ _ _ _ _ _ => by rw [mail]) fun r hr => ?_
  simp [halted, ended] at hr
end Two
open Two
theorem stepTwo : StepTwo := fun Γ π R₀ C test n Qr z st g b d i run x T ⟨es, sigs, o, ex, ev⟩ sane nc adm tied => by
  subst ex
  have hi : i ∉ C := adm.1
  obtain ⟨r, hr, et⟩ : ∃ r, d.runOf i run = some r ∧ r.trail = [] := by
    have := sane.view i hi run
    rw [ev] at this
    rcases e : d.runOf i run with _ | r <;> rw [e] at this
    · cases this
    · exact ⟨r, rfl, (congrArg Prod.fst (Option.some.inj this)).symm⟩
  have idle := sane.idle i hi run r hr
  obtain ⟨b₀, s₀, fst, own, -⟩ := sane.own i hi run r hr
  have wires := tied.wires i hi run r hr _ fst
  have es₁ := tied.state i hi
  have hr' : ((st i).1.1 run).1 = some r := by rw [es₁]; exact hr
  have hr₀ : ((d.game.state i).1 run).1 = some r := hr
  have v := verdict_iff tied sane sigs fun l => .inl ([], es l)
  simp only [wiredOn, working, ev, Option.elim_some, List.length_nil, if_true]
  rw [if_pos ⟨r, hr', et⟩, inner, step_next, hr', Option.elim_some, serve_seq, below_checks, pure_bind, et]
  set d₀ : Desk π test := { d with register.fixed := True }
  have stop (w : Wire π) (hw : w.sig = none) : (do
      let r ← (pure (halted test run (st i).1) : Calls₅ Γ _).serve (below C z i g.keys es sigs) (w, { g with fixed := True }, b)
      out run (st i) (st i).2.2 <$> if ∃ y ∈ (r.1.2.1 run).1, y.dealt then
        inner C z i run g.keys es sigs (.inr (.seal (fun _ => [], r.2.1.sealed))) r.1.2 r.2 else pure r) =
      pure ((((.quiet, none), []), (halted test run (st i).1).2, update (st i).2.1 run w, (st i).2.2), { g with fixed := True }, b) := by
    rw [serve_pure, pure_bind, if_neg (by simp [halted, ended]), map_pure, out, hw]; rfl
  by_cases raw : ∀ l, ∃ s ∈ sigs l, π.checks (d.register.keys l).1 (π.text (l, .inl ([], es l))) s
  swap
  · rw [if_neg raw, if_neg fun a => raw (v.1 a.1).1, stop _ rfl, acting_halt _ _ _ _ _ _ _ _ (by simp [d₀, hr₀, idle])]
    exact Sim.pure ⟨rfl, .inr (tied_halt tied hi _ (by rw [es₁]; rfl) rfl rfl rfl (fun _ _ => rfl) rfl rfl)⟩
  rw [if_pos raw, dealing_via]
  set d₁ := d₀.enter C fun l => .inl ([], es l)
  have sg (l) (hl : l ∉ C) : d₁.board.signed l = d.board.signed l := if_neg hl
  have e₁ : d₁.game.state i = (st i).1 := es₁.symm
  rw [e₁, step_next, hr', Option.elim_some, serve_seq, hosted_checks, pure_bind, et]
  by_cases good : (∀ l, verdict C z g.keys sigs b l (.inl ([], es l))) ∧ es i = r.own ∧ ¬ r.dealt
  swap
  · rw [if_neg good, if_neg fun a => good ⟨v.2 ⟨raw, a.1⟩, a.2⟩, stop _ rfl, serve_pure, pure_bind]
    refine Sim.skip _ fun p _ _ => Sim.skip _ fun σ _ _ => ?_
    rw [acting_halt _ _ _ _ _ _ _ _ (by simp [noted, Desk.flag, after, halted, ended])]
    refine Sim.pure ⟨rfl, .inr (tied_halt tied hi _ ?_ rfl rfl rfl sg rfl rfl)⟩
    simp [noted, Desk.flag, after, halted, ended, d₁, d₀, Desk.enter, Desk.setBoard]
  rw [if_pos good, if_pos rfl, if_pos (by exact ⟨(v.1 good.1).2, good.2⟩)]
  dsimp only
  simp only [serve_seq, serve_sample, bind_map_left, bind_assoc, serve_pure, pure_bind]
  refine Sim.both _ fun x T₁ _ => ?_
  obtain ⟨o', e⟩ := hosted_sends C z i es x d₁
  rw [e, pure_bind]
  set s₁ := ended test run (st i).1 .quiet (some { r with trail := [es], dealt := true }) (((st i).1.1 run).2, (st i).1.2) with hs₁
  set d₂ := after i run (.inr (.next es)) d₁
    (s₁, { d₁.setBoard { d₁.board with mail := posted i es x (fun _ => True) d₁.board.mail } with odd := o' }) with hd₂
  have e₂ : d₂.game.state i = s₁.2 := update_self ..
  have r₂ : (s₁.2.1 run).1 = some { r with trail := [es], dealt := true } := by simp [s₁, ended]
  have ok : ∃ y ∈ ((d₂.game.state i).1 run).1, y.dealt := ⟨_, by rw [e₂]; exact r₂, rfl⟩
  have eb : es i = b₀ := good.2.1.trans (own et).1
  have u₂ : Unique d₂ := sane.unique
  have mix (l) : d₂.mixed es i l = some <$> ask (.key (named es i l) (s₀ l)) := u₂.mixed (run := run) nc (by rw [eb]; exact fst) l
  have seed (y : PieceSet Γ.ρ × Party Γ.ρ) (a : Deals i y.1) (a' : y.2 ∉ y.1.1) : d₂.board.mail (es, y) = some (x y.1) := if_pos ⟨rfl, a, a', trivial⟩
  unfold rest
  refine Sim.early (noDraw_via C z (noDraw_across fun y => ?_)) fun p T₂ _ gp => Sim.early (noDraw_via C z (noDraw_across fun y => ?_)) fun σ T₃ ext gσ => ?_
  · split_ifs
    · rw [mix]; exact noDraw_bind (noDraw_map (noDraw_call _)) fun _ => noDraw_call _
    · trivial
  · unfold Two.sealing
    split_ifs with _ _ q
    · trivial
    · trivial
    · exact noDraw_map (noDraw_call _)
    · exact absurd ⟨by omega, ok⟩ q
  rw [via_across] at gp gσ
  let w₁ : Wire π := { (st i).2.1 run with got := fun l => if l = i then 0 else got C z i ((es l).tag.1 i), sig := none }
  refine Sim.known (below_sends C z i g.keys es sigs es x σ w₁ _ (wires.sealed et) (fun y a a' ne => ?_) fun y a => ?_) ?_
  · have h := gσ.of_across y
    have gt : (if y.2 = i then 0 else got C z i ((es y.2).tag.1 i)) = got C z i ((es y.2).tag.1 i) := if_neg ne
    rw [Two.sealing, if_neg (fun q => q.elim (· a) fun q => q.elim a' ne), seed y a a'] at h
    by_cases c : y.2 ∈ C
    · have h' := (gp.ext ext).of_across y
      rw [if_pos ⟨c, a, a'⟩, mix, bind_map_left, via_bind, via_ask, ← key_mixed C z i (w := w₁) hi c (wires.mixed _ c) gt] at h'
      rw [if_pos c] at h
      have pa (a : B32) : Prog.via (tr C z) (ask (.pub (.pad ((some a).getD 0) y.1))) = padAt a y.1 := via_ask C z (.pub (.pad a y.1))
      exact ⟨p y, by simpa only [pa] using h', h⟩
    · rw [if_neg c, if_pos ⟨by omega, ok⟩, via_map, via_ask, tr_pad C z i hi c,
        ← key_honest C z i (w := w₁) hi c ne (by rw [eb]; exact wires.sent _ c ne) gt] at h
      exact h.of_map
  · have h := gσ.of_across y
    rw [Two.sealing, if_pos a] at h
    exact h.symm
  have e₃ : (noted C z i es d₂ (∃ y ∈ ((d₂.game.state i).1 run).1, y.dealt) σ).game.state i = s₁.2 := e₂
  rw [if_pos ⟨_, r₂, rfl⟩, inner, acting_via, e₃, step_seal, r₂]
  simp only [Option.filter_some, if_true, Option.elim_some]
  rw [below_closing, hosted_closing, pure_bind, Functor.map_map]
  refine Sim.both_map _ fun sg' => ⟨rfl, .inr ?_⟩
  refine tied.step (run := run) ?_ (fun run' e => ⟨by simp [out, s₁, ended, e], update_of_ne e ..⟩) hi
    (show d.count = update d.count i (st i).2.2 by rw [tied.count i hi, update_eq_self]) tied.keys rfl tied.live tied.coins
    (signed_cons (d := noted C z i es d₂ _ σ) (fun l hl y => (tied.signed l hl y).trans (by rw [← sg l hl]; rfl)) _) (fun _ _ => rfl)
    (fun j hj run' ne r' hr' len U dl => if_neg ?_) fun r' hr' y hy => ?_
  · exact update_idem ..
  · rintro ⟨q, dl', -⟩
    cases deals_unique dl dl'
    obtain ⟨b', s', fst', -, own'⟩ := sane.own i hi run' r' hr'
    have := (own' fun e => by simp [e] at len).1
    rw [show r'.trail.step 1 = es from q, eb] at this
    exact ne (by rw [sane.unique.2 nc i run run' _ _ fst fst' (by rw [this])])
  · cases Option.some.inj (fst.symm.trans hy)
    have : r' = { trail := [es], own := { tag := (fun _ => [], σ) } } := by simpa [out, ended, eq_comm] using hr'
    subst this
    simp only [out, update_self]
    exact ⟨wires.mixed, wires.sent, fun e => (nomatch e), fun _ l ne => if_neg ne,
      fun _ U dl => (seed (U, i) dl (Deals.notMem dl)).trans (congrArg some (if_pos dl).symm)⟩

end Glaze.Game.Generated.Seal.Follow
