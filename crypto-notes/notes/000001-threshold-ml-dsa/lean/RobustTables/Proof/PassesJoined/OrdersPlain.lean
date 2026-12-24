import RobustTables.Proof.PassesJoined.OrdersRound
import RobustTables.Proof.Blame.Orders

/-! # Blame with joined accounts and the run on messages: plain orders, the requests of a list, and the first order -/
noncomputable section
namespace RobustTables.Passes.Onward
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows Net Dossier ending noted fails toll Adds Gathers Admitted)
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys Keys logged Told Holding)
open RobustTables.Knitting (Fns Under Links Hid Records Seats Note Log mid low more keysIn noting Clash summaryOf Asked lowered tower feignedActs falseOf Tracks Named)
open RobustTables.Blame (Count moveFee counting Safely Calm Sub Ideal Peeps peer peeping trim Placed apart)
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party}
namespace Ordering
open MoulinCores (coupled_seq coupled_binds)
open RobustTables.Blame (until_bind coupled_supp coupled_left mem_path)
set_option linter.unusedSectionVars false
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {ε : ℝ} {key : Key} {g : Fns J C} {u u' u'' : Sim J C} {v : Ideal X} {α β γ δ : Type} {D : ℤ}
variable {Z : J.Cheats C} {b : Keys J.Y} {N : J.Net Z.σ}

/-- An answer that is one move. -/
theorem acts_one {x : X.Move} {f : x.Reply → Option α} {a} (h : Acts U w Q key g (Option.join <$> passed (f <$> Firm.play x)) u a u') :
    ∃ r, Step U w Q key g (.inr (.move (.inl x))) u r u' ∧ a = r.bind f := by
  obtain ⟨o, ⟨r, y, s, h⟩, rfl⟩ := path_map.1 h
  cases r <;> obtain ⟨rfl, rfl⟩ := h <;> exact ⟨_, s, rfl⟩
theorem honest_among (k : Kit J C U ε) {S : Finset p.Party} (h : #S = p.T) : ∃ j, j ∈ S \ C := by
  have a := card_le_card k.fine.sub
  have := k.fine.card; have := k.fine.ok.holders.2.1; have := le_card_sdiff C S
  exact card_pos.1 (by omega)
/-- A move of a signer counts. -/
theorem counted (k : Kit J C U ε) {x : Call p} {n r} (l : Grows u u') (s : Step U w Q key g (.inr (.move (.inl (.late (.call x n))))) u' r u'') :
    u.count.2.2 + 1 ≤ u''.count.2.2 := by
  rw [(k.recorded p X J C U w Q ε key g k.fine k.ok _ u' r u'' s).1]
  exact Nat.succ_le_succ l.count.2.2
theorem fits_does {M O s F told} {x : J.Deed C} (h : Fitting M O s F told (.inr x)) : Safely (Fitting M O s F told) (fun _ => True) (Knit.does x) := ⟨h, fun _ => trivial⟩
/-- The part of the first order that the cheaters carry out fits. -/
theorem key_fits (k : Kit J C U ε) (r s told) : Safely (Fitting N.fixed N.begun s N.front told) (fun a => ∃ o T, a.2 = { N with own := o, asked := T })
    (clerk Z (.hear .key r) N) := by
  refine (k.fits _ N s told).bind ?_
  rintro ⟨_, _⟩ ⟨o, T, rfl⟩
  refine (Safely.forM fun j _ => (fits_does (x := .secret j) trivial).map fun _ _ => trivial).bind fun _ _ => ?_
  refine (k.fits .fix { N with own := o, asked := T } s told).bind ?_
  rintro ⟨y, _⟩ ⟨o', T', rfl⟩
  exact (fits_does (x := .fix y.1.1 y.1.2) trivial).bind fun _ _ => (fits_does (x := .move (.inr (.fix y.2))) trivial).bind fun _ _ => ⟨o', T', rfl⟩
/-- After it the streams are named, and the cheaters hold their keys. -/
theorem key_held (k : Kit J C U ε) (along : Along) {r a} {N' : X.Net (cheats U w Z (extras g) b).σ} (m : Mid key D N u N' v) (h : Acts U w Q key g (clerk Z (.hear .key r) N) u a u') :
    u'.Bad ∨ (u'.oath.fixed ≠ none ∧ u'.board.known ≠ none) ∧ ∀ j ∈ C, j ∈ u'.book.shown := by
  have along := along p X J C U w Q ε key g k.fine k.ok
  have small := k.small p X J C U w Q ε key g k.fine k.ok
  have keeps := k.keeps p X J C U w Q ε key g k.fine k.ok
  have tells (x) (M : J.Net Z.σ) (F s) (e : M.front = F) : Safely (Fitting M.fixed M.begun s F fun _ => False)
      (fun r => ∃ o T, r.2 = { M with own := o, asked := T }) (Knit.tell Z x M) := by subst e; exact k.fits x M s _
  obtain ⟨⟨_, M⟩, u₁, h₁, h⟩ := path_bind.1 h
  obtain ⟨_, u₂, h₂, h⟩ := path_bind.1 h
  obtain ⟨⟨y, M'⟩, u₃, h₃, h⟩ := path_bind.1 h
  obtain ⟨_, u₄, h₄, h⟩ := path_bind.1 h
  obtain ⟨_, u₅, h₅, -, rfl⟩ := path_bind.1 h
  obtain ⟨-, -, fix⟩ := (small u₃ u₄).2.2.2.2.2 _ _ _ (acts_does h₄)
  obtain bad | ⟨⟨o, T, rfl⟩, i₁, l₁, -, f₁⟩ := along _ _ _ N.fixed N.begun u.state (fun _ => False) u _ u₁ (tells _ N _ _ m.front) m.inv (.refl _) m.named m.begun h₁
  · exact .inl (k.acts h₅ (k.acts h₄ (k.acts h₃ (k.acts h₂ bad))))
  have two := path_forM (I := fun l x => x.Bad ∨ Upheld U w key g x ∧ Grows u x ∧ x.front = u.front ∧ ∀ j ∈ C, j ∈ l ∨ j ∈ x.book.shown) (fun j l x x' i s => ?_) h₂
    (.inr ⟨i₁, l₁, f₁, fun j hj => .inl (mem_toList.2 hj)⟩)
  swap
  · obtain ⟨z, s, -⟩ := path_map.1 s
    obtain bad | ⟨i, l₀, f, shown⟩ := i
    · exact .inl (k.acts s bad)
    obtain ⟨l', i'⟩ := keeps (.inr (.secret j)) x z x' trivial i trivial (acts_does s)
    obtain ⟨e, -, -, now⟩ := (small x x').2.2.2.2.1 j z (acts_does s)
    refine i'.imp_right fun i' => ⟨i', grows_trans l₀ l', (congrArg (·.1.1.front) e).trans f, fun n hx => ?_⟩
    rcases shown n hx with c | c
    · exact (List.mem_cons.1 c).elim (fun c => .inr (c ▸ now (c ▸ hx))) .inl
    · exact .inr (l'.shown c)
  obtain bad | ⟨i₂, l₂, f₂, shown⟩ := two
  · exact .inl (k.acts h₅ (k.acts h₄ (k.acts h₃ bad)))
  obtain bad | ⟨-, i₃, l₃, -⟩ := along _ _ _ N.fixed N.begun u₂.state (fun _ => False) u₂ _ u₃
    (tells .fix { N with own := o, asked := T } _ _ (m.front.trans f₂.symm)) i₂ (.refl _) (f₂ ▸ m.named) (fun c hc => begun_later m.inv i₂ l₂ (m.begun c hc)) h₃
  · exact .inl (k.acts h₅ (k.acts h₄ bad))
  obtain ⟨l₄, bad | i₄⟩ := keeps (.inr (.fix y.1.1 y.1.2)) u₃ _ u₄ trivial i₃ trivial (acts_does h₄)
  · exact .inl (k.acts h₅ bad)
  obtain ⟨l₅, bad | i₅⟩ := keeps (.inr (.move (.inr (.fix y.2)))) u₄ _ u' trivial i₄ trivial (acts_does h₅)
  · exact .inl bad
  refine .inr ⟨⟨?_, ?_⟩, fun j hj => l₅.shown (l₄.shown (l₃.shown ((shown j hj).resolve_left List.not_mem_nil)))⟩
  · obtain ⟨x, e⟩ := Option.ne_none_iff_exists'.1 fix
    rw [l₅.fixed x e]; nofun
  · obtain ⟨-, -, -, -, -, z, hz, -, e, -⟩ := k.turns p X J C U w Q ε key g k.fine k.ok u₄ u' _ _ i₄ (acts_does h₅)
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hz
    have a : u'.board.known = u'.track.known := i₅.tracks.2.1
    have a' : u'.track.known = _ := congrArg (·.1.2.1.known) e
    rw [a, a']; nofun
end Ordering
open Ordering
open RobustTables.Blame.Ordering (list_laid keyed_of)
variable (outer : Outer) (inside : Inside) (tells : Tells) (owns : Owns) (keeps : Onward.Keeps) (recorded : Recorded) (moves : OnMoves) (small : OnSmall) (turns : OnTurn)
include outer inside tells owns keeps recorded moves small turns

theorem plain_of (marginal : Marginal) : Plain := fun p X J _ _ _ C U w Q ε key g fine ok Z b x l n hx =>
  have k : Kit J C U ε := ⟨fine, ok, outer, inside, tells, owns, keeps, recorded, moves, small, turns⟩
  alike k (fun _ _ t => t.own) fun N u N' v t => ((Mid.of_tied (N := N) (u := u) t).easy k marginal hx t.ready.key).mono fun _ _ _ _ ⟨e, m, l'⟩ =>
    ⟨e, fun o => Mid.tied (N := N) (u := u) t m l' o (by have : u.count.2.2 ≤ _ := l'.count.2.2; omega)⟩

theorem requests_of : Requests := fun p X J _ _ _ C U w Q ε key g fine ok Z b n => by
  have k : Kit J C U ε := ⟨fine, ok, outer, inside, tells, owns, keeps, recorded, moves, small, turns⟩
  refine ⟨fun l card => alike k (fun _ _ t => t.own) fun N u N' v t => ?_, fun l S c toss D more card => alike k (fun _ _ t => t.own) fun N u N' v t => ?_⟩
  · obtain ⟨j, hj⟩ := honest_among k card
    refine ((Mid.of_tied (N := N) (u := u) t).round k (r := .list l) (P := fun _ a u' => u.count.2.2 + 1 ≤ u'.count.2.2 ∧ (a ≠ none → Laid u'.state.2.1.desk l)) (by simp) (by simp)
      (fun _ _ _ _ e l' => ⟨e.1.trans l'.count.2.2, fun a => laid_later l'.later (e.2 a)⟩) fun j _ u₁ a u' i l' i' s => ?_).mono ?_
    · obtain ⟨r, s', rfl⟩ := acts_one s
      refine ⟨counted k l' s', fun e => ?_⟩
      obtain ⟨-, -, y, rfl, mv⟩ := ((moves p X J C U w Q ε key g fine ok u₁ u' i).2.1 _ r s').2.2.2.2 (passed_of id)
      exact list_laid mv i'.sane fun c => e (by rw [Option.bind_some, c]; rfl)
    · rintro a u' a' v' ⟨e, m, l', facts⟩
      have c := (facts j hj).1
      refine ⟨e, fun o => ⟨Mid.tied (N := N) (u := u) t m l' o (by omega), fun all => ?_⟩⟩
      have t' := Mid.tied (N := N) (u := u) (n' := n + 1) t m l' o (by omega)
      exact ⟨t'.inv, t'.ready, t'.near, t'.own, t'.held, t'.front, t'.named, t'.off, t'.begun, fun x hx => by
        cases hx; exact (facts j hj).2 (all j (mem_sdiff.1 hj).1)⟩
  · obtain ⟨j, hj⟩ := honest_among k card
    refine ((Mid.of_tied (N := N) (u := u) t).round k (r := .step c toss D more) (P := fun _ _ u' => u.count.2.2 + 1 ≤ u'.count.2.2) (by simp) (by simp)
      (fun _ _ _ _ e l' => e.trans l'.count.2.2) fun j _ u₁ a u' i l' i' s => ?_).mono ?_
    · obtain ⟨r, s, -⟩ := acts_one s
      exact counted k l' s
    · rintro a u' a' v' ⟨e, m, l', facts⟩
      have c := facts j hj
      exact ⟨e, fun o => Mid.tied (N := N) (u := u) t m l' o (by omega)⟩

theorem first_of (along : Along) (starts : Starts) : First := fun p X J _ _ _ C U w Q ε key g fine ok Z b hb => by
  have k : Kit J C U ε := ⟨fine, ok, outer, inside, tells, owns, keeps, recorded, moves, small, turns⟩
  refine alike k ?_ ?_
  · rintro _ _ ⟨-, rfl⟩
    exact ⟨rfl, nofun, nofun, fun _ => ⟨rfl, nofun⟩, nofun, fun _ => nofun⟩
  rintro N u N' v ⟨e, e'⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
  have m : Mid key 0 ({ own := Z.start } : J.Net Z.σ) (.start b) ({ own := (cheats U w Z (extras g) b).start } : X.Net (cheats U w Z (extras g) b).σ) (0, {}, {}, {}) :=
    ⟨starts p X J C U w Q ε key g fine ok b hb, ⟨rfl, le_rfl, le_rfl, by simp [Sim.start]⟩, rfl, rfl, rfl, fun _ e => (e rfl).elim, ⟨empty_subset _, id⟩, nofun⟩
  have e₁ (N : J.Net Z.σ) : Knit.network Z (.inr .key) N = (do
      let r ← Knit.signers .key
      let a ← clerk Z (.hear .key r) N
      let y ← Knit.naming Z none a.2
      pure (r, y.2)) := by simp only [Knit.network, Knit.aloud, clerk, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  have e₂ (N : X.Net (cheats U w Z (extras g) b).σ) : Firm.network C (cheats U w Z (extras g) b) (.inr .key) N = (do
      let r ← Firm.signers .key
      let a ← Firm.tell (cheats U w Z (extras g) b) (.hear .key r.1) N
      let y ← Firm.naming (cheats U w Z (extras g) b) none a.2
      pure (r.1, y.2)) := by simp only [Firm.network, Firm.aloud, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  rw [e₁, e₂]
  refine (m.signers k .key nofun).bind k ?_
  rintro _ u₁ r v₁ ⟨rfl, m₁, -, s⟩
  refine (Pair.bad (R := fun a u' a' v' => Mid key 0 a.2 u' a'.2 v' ∧ Grows u₁ u' ∧ (u'.oath.fixed ≠ none ∧ u'.board.known ≠ none) ∧ ∀ j ∈ C, j ∈ u'.book.shown)
    ((m₁.clerk k (x := .hear .key r.1) (f := id) (id_map _).symm (key_fits k _ _ _)).path.mono ?_)).bind k ?_
  · rintro ⟨_, M⟩ u₂ a' v₂ ⟨⟨⟨o, T, rfl⟩, -, e₂, e₃, i, n, l, f, -⟩, acts⟩
    exact (key_held k along m₁ acts).imp_right fun h => ⟨⟨i, n, e₂, e₃.trans m₁.fixed, f ▸ m₁.front, f ▸ m₁.named, m₁.off, fun c hc => begun_later m₁.inv i l (m₁.begun c hc)⟩, l, h⟩
  rintro a u₂ a' v₂ ⟨m₂, l₂, fix, shown⟩
  refine (m₂.naming k (y := none) nofun fun _ => fix).bind k ?_
  rintro y u₃ y' v₃ ⟨-, m₃, l₃, named⟩
  refine .pure ⟨rfl, fun o => ⟨m₃.off, fun c => ⟨m₃.inv, ⟨keyed_later (keyed_of s c) (grows_trans l₂ l₃), named, fun j hj => l₃.shown (shown j hj)⟩,
    ⟨m₃.near.state, m₃.near.hash, m₃.near.tries, m₃.near.others.trans (by dsimp only; omega)⟩, o, m₃.held, m₃.front, m₃.named, m₃.off, m₃.begun, nofun⟩⟩⟩


end RobustTables.Passes.Onward
