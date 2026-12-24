import Rime.Mldsa87.Proof.Stamped.OpenCell
import Rime.Mldsa87.Proof.Stamped.OpenRoute
open Common.Hop Rime.Mldsa87.Share.Hop
noncomputable section
namespace Rime.Mldsa87.Share.Open
open Classical Common Rime.Mldsa87.Share.Hop Rime.Kit
open Function hiding eval
open Shared.Games Shared.GamesRime
variable {ρ : Row} {W : World ρ.n}
abbrev Up (ρ : Row) (W : World ρ.n) := Two (Reply ρ W) (Low.Ans (ρ := ρ) (W := W))
def lifted : (z : Low ρ W) → Prog (Ask ρ W ⊕ Low ρ W) (Up ρ W) z.Ans
  | .f y => if h : Shaped ρ y then call (R := Up ρ W) (.inl (.ask (some (toDig y)) (toDig (y.drop 66)) (rest (blanked y) h.short))) else call (R := Up ρ W) (.inr (.f y))
  | .s (.session D mu) => call (R := Up ρ W) (.inl (.ask none D (.inr (mu, .inl ()))))
  | .s (.digits D mu k) => call (R := Up ρ W) (.inl (.ask none D (.inr (mu, .inr (.inl k)))))
  | .s (.offset D mu k) => call (R := Up ρ W) (.inl (.ask none D (.inr (mu, .inr (.inr k)))))
  | .dig _ => pure 0
  | z => call (R := Up ρ W) (.inr z)
theorem lifted_pos {y} (h : Shaped ρ y) : lifted (W := W) (.f y) =
    .ask (.inl (.ask (some (toDig y)) (toDig (y.drop 66)) (rest (blanked y) h.short))) fun v => .ret (id v) := dif_pos h
theorem lifted_neg {y} (h : ¬ Shaped ρ y) : lifted (W := W) (.f y) = call (R := Up ρ W) (.inr (.f y)) := dif_neg h
def opened (n : Fin W.qC) (tr : Dig) : Prog (Ask ρ W ⊕ Low ρ W) (Up ρ W) Dig :=
  .ask (.inl (.open n [some tr, none])) fun d => .ret (d.getD 0)
def opening : Sim ρ W (Up ρ W) := onto lifted opened summed false false
abbrev below (new : Bool) : (y : Ask ρ W ⊕ Low ρ W) → Log W → Prog (Low ρ W ⊕ Cell ρ W) (Wide ρ W) (Up ρ W y × Log W) :=
  Hop.under Low.Ans (host new)
def host' (new : Bool) : (y : Ask ρ W ⊕ Low ρ W) → Log W → Prog (Low ρ W ⊕ Cell ρ W) (Wide ρ W) (Up ρ W y × Log W)
  | .inl (.open t ps), l => if t ∈ l.map (·.1) then .ret (none, l) else .ask (.inl (.dig t)) fun d => .ret (some d, (t, d, ps) :: l)
  | y, l => below new y l
def bad : Ask ρ W ⊕ Low ρ W → Bool | .inl (.open ..) | .inr (.dig _) => true | _ => false
def own (c : Low ρ W ⊕ Cell ρ W) : Prop := ∃ n, c = .inl (.dig n)
theorem lifted_cases (z : Low ρ W) : (∃ v, lifted z = .ret v) ∨ (∃ p d w, ∃ φ : Rest.Ans w → z.Ans,
    lifted z = .ask (.inl (.ask p d w)) fun v => .ret (φ v)) ∨ bad (.inr z) = false ∧ lifted z = call (R := Up ρ W) (.inr z) := by
  rcases z with x | y | _ | _ | _ | _ | _ | _ | _ | _ | _
  · cases x <;> first
      | exact .inr (.inr ⟨rfl, rfl⟩) | exact .inr (.inl ⟨none, _, .inr (_, .inl ()), id, rfl⟩)
      | exact .inr (.inl ⟨none, _, .inr (_, .inr (.inl _)), id, rfl⟩) | exact .inr (.inl ⟨none, _, .inr (_, .inr (.inr _)), id, rfl⟩)
  · by_cases h : Shaped ρ y
    exacts [.inr (.inl ⟨_, _, _, _, lifted_pos h⟩), .inr (.inr ⟨rfl, lifted_neg h⟩)]
  all_goals first | exact .inr (.inr ⟨rfl, rfl⟩) | exact .inl ⟨_, rfl⟩
theorem quiet {c : Ask ρ W ⊕ Low ρ W → Bool} (h : ∀ y, bad y = false → c y = false) (z : Low ρ W) : Law.Calls c (lifted z) 0 := by
  rcases lifted_cases z with ⟨v, e⟩ | ⟨p, d, w, φ, e⟩ | ⟨b, e⟩ <;> rw [e]
  exacts [trivial, ⟨by rw [h _ rfl]; rfl, fun _ => trivial⟩, ⟨by rw [h _ b]; rfl, fun _ => trivial⟩]
theorem noDraw_lifted (z : Low ρ W) : NoDraw (lifted z) := by
  rcases lifted_cases z with ⟨v, e⟩ | ⟨p, d, w, φ, e⟩ | ⟨b, e⟩ <;> rw [e]
  exacts [trivial, fun _ => trivial, fun _ => trivial]
theorem same (new : Bool) (l : Log W) (y) (h : bad y = false) : host' (ρ := ρ) new y l = below new y l := by
  rcases y with (_ | _) | _ <;> first | rfl | cases h
theorem calm (new : Bool) (l : Log W) : Calm own bad (below (ρ := ρ) new) l := by
  rintro ((⟨p, d, w⟩ | _) | z) h
  · exact .inr ⟨.inr (addr new l p d, w), fun ⟨_, e⟩ => (nomatch e), id, rfl⟩
  · cases h
  · exact .inr ⟨.inl z, fun ⟨_, e⟩ => (by cases e; cases h), id, rfl⟩
theorem mem_view {l : List (Plan ρ W)} {n} (h : n ∉ l.map (·.n)) : n ∉ (view l).map (·.1) := by rwa [view, List.map_map]
abbrev law (ρ : Row) (W : World ρ.n) := laws (Low.law (ρ := ρ) (W := W) true) fun c : Cell ρ W => unif c.2.Ans
variable (C' : PieceSet (Gs ρ W)) (A : Player ρ W) (new : Bool)
theorem drawn : worth (lazyBy (law ρ W) (below new)) (Hop.whole C' opening true A) ([], fun _ => none) =
    worth (lazyBy (law ρ W) (host' new)) (Hop.whole C' opening true A) ([], fun _ => none) := by
  let free (K : Kept ρ W) : Set (Low ρ W ⊕ Cell ρ W) := {c | ∃ n ∉ K.book.plans.map (·.n), c = .inl (.dig n)}
  let Rel (K : Kept ρ W) (s : Log W × Tab (Wide ρ W)) (K' : Kept ρ W) (s' : Log W × Tab (Wide ρ W)) : Prop :=
    K = K' ∧ s.1 = view K.book.plans ∧ s'.1 = s.1 ∧ Spare own (free K) s.2 s'.2
  have read (K z s s') (r : Rel K s K s') : Read (lazyBy (law ρ W) (below new)) (lazyBy (law ρ W) (host' new)) Rel K K
      (lifted z) s (lifted z) s' := by
    obtain ⟨l, T⟩ := s; obtain ⟨_, T'⟩ := s'; obtain ⟨-, e, rfl, r⟩ := r
    exact (calm_tied (calm new _) (same new _) (quiet (fun _ h => h) z) r).mono fun a b x =>
      ⟨x.1, rfl, x.2.1.trans e, x.2.2.1.trans x.2.1.symm, x.2.2.2⟩
  refine worth_eq C' (Rel := Rel) (match_same (fun _ _ _ _ r => r.1) read (fun K K₁ s s' e _ _ r => ⟨rfl, e ▸ r.2.1, r.2.2.1, ?_⟩)
    (both_summed (fun _ _ _ _ r => r.1) fun _ _ _ _ r => ⟨rfl, r.2⟩)) (tame_over keeps_summed _ _) ?_
    (fun _ _ _ _ _ r => r.1 ▸ Iff.rfl) ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ ⟨n, _, e⟩ => ⟨⟨n, e⟩, rfl⟩⟩ A
  · simp only [free, e]; exact r.2.2.2
  · rintro s G i l a c t _ t' - - - - r
    obtain rfl := r.1
    refine at_binds r (fun t t' r => read_hashes (read _) r _ _ _ _)
      (fun t t' r => read_slots (read _) r _ _ _ _ _) ?_ (fun _ _ _ _ r => r.1) fun _ _ _ _ r => ⟨rfl, r.2⟩
    rintro o sl tr ⟨_, T⟩ ⟨_, T'⟩ ⟨-, rfl, rfl, r⟩
    have m := mem_view o.2
    let next (d : Dig) : Log W := (a.n, d, [some tr, none]) :: view s.kept.book.plans
    have e₁ : lawWith (lazyBy (law ρ W) (below new)) (opened a.n tr) (view s.kept.book.plans, T) =
        (law ρ W (.inl (.dig a.n))).map fun d => (d, next d, T) := by
      simp only [opened, lawWith, lazyBy, below, Hop.under, host, if_neg m]
      exact (PMF.bind_map ..).trans (PMF.bind_bind ..) |>.trans (congrArg _ (funext fun d => PMF.pure_bind ..))
    have e₂ : lawWith (lazyBy (law ρ W) (host' new)) (opened a.n tr) (view s.kept.book.plans, T') =
        (lazyT (law ρ W) (call (R := Wide ρ W) (.inl (.dig a.n))) T').map fun r => (r.1, next r.1, r.2) := by
      simp only [opened, lawWith, lazyBy, host', if_neg m]
      erw [lazyT_map (fun d => (some d, next d)) (call (R := Wide ρ W) (.inl (.dig a.n))) T']
      rw [PMF.map_comp, PMF.bind_map]; rfl
    rw [e₁, e₂]
    refine (r.draw ⟨a.n, o.2, rfl⟩).map fun d x e => ⟨e.1, rfl, rfl, by rw [e.1], e.2.mono fun c ⟨n, hn, q⟩ => ?_⟩
    rw [Kept.planned, List.map_cons, List.mem_cons, not_or] at hn
    exact ⟨⟨n, hn.2, q⟩, fun h => hn.1 (by cases q; cases h; rfl)⟩
theorem fixedAt (G : (c : Low ρ W ⊕ Cell ρ W) → Wide ρ W c) :
    worth (fun y l => fixed G (host' new y l)) (Hop.whole C' opening true A) [] =
      worth (still fun z => (place z).2 (G (place z).1)) (Hop.whole C' (phase summed new false) true A) () := by
  have calm' (l : Log W) : Calm own bad (host' (ρ := ρ) new) l := fun y h => same new l y h ▸ calm new l y h
  refine worth_view C' view (fun l z => eval (fun y => (eval G (host' new y l)).1) (lifted z))
    (fun l z => calm_fixed (calm' l) G (quiet (fun _ h => h) z) (noDraw_lifted z)) (fun b x => ?_) (fun b y => ?_)
    (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun l P m d => ?_) A
  · have a := addr_under new b
    cases x <;> simp only [reads] <;> try rfl
    · cases b.cells _ <;> rfl
    · cases b.stamps _ <;> rfl
    all_goals
      show G (.inr (addr new (view b.plans) none _, _)) = _
      rw [a]; generalize (if new = true then _ else none : Option (Plan ρ W)) = o; cases o <;> rfl
  · show eval _ (lifted (.f y)) = _
    by_cases h : Shaped ρ y
    · rw [lifted_pos h]
      show G (.inr (addr new (view b.plans) _ _, _)) = _
      rw [addr_over new b h, hashes]
      generalize (if new = true then b.over y else none) = o
      cases o with
      | none => show _ = (place (.f y)).2 (G (place (.f y)).1); rw [place, dif_pos h]; rfl
      | some P =>
        show _ = (place (.mu P.n (blanked y))).2 (G (place (.mu P.n (blanked y))).1)
        rw [place, dif_pos h.short, toDig_blanked h]; rfl
    · rw [lifted_neg h, hashes, over_none b h, ite_self]
      show G (.inl (.f y)) = (place (.f y)).2 (G (place (.f y)).1)
      rw [place, dif_neg h]; rfl
  · simp only [opened, lawWith, host', if_neg (mem_view m), fixed, PMF.pure_bind]
    show PMF.pure (G (.inl (.dig P.n)), (P.n, G (.inl (.dig P.n)), _) :: view l) = PMF.pure (P.D, (P.n, P.D, _) :: view l)
    rw [d]; rfl
theorem through (T : Tools) : (Activate.game (Fin W.qC) (Option Dig) Dig Rest.Ans new).chance ((relay C' true true opening).run A) =
    (stored C' true (phase summed new false) true).chance A := by
  have : ∀ c, Countable (Wide ρ W c) := fun c => by cases c <;> infer_instance
  rw [game_eq, chance_box, chance_stored, lazy_served, drawn, ← lazy_served, ← T.tables.1 _ _ _ _ _ _ (law ρ W) (fun z => (place z).1)
    (fun z => (place z).2) _ (LeftInverse.injective back_place) (law_place true)]
  refine congrArg _ (lazy_of_fixed _ fun G => ?_)
  rw [fixed_served, fixedAt, fixed_via fun z => noDraw_map _ (noDraw_call _), fixed_still]; rfl
theorem quiet_opening : Hop.Quiet (opening (ρ := ρ) (W := W)) (onBelow fun c : Ask ρ W => !c matches .ask ..) := by
  have q := quiet (ρ := ρ) (W := W) (c := onBelow fun c : Ask ρ W => !c matches .ask ..) (by rintro ((_ | _) | _) h <;> first | rfl | cases h)
  have v {α : Type} {p : L ρ W α} {n} (h : Law.Calls (fun _ => true) p n) : Law.Calls (onBelow fun c : Ask ρ W => !c matches .ask ..) (p.via lifted) 0 :=
    Law.calls_mono (calls_via h fun z => Law.calls_mono (q z) (Nat.zero_le (0 * _))) (by simp)
  have f (b : Book ρ W) (y) := hashes_via lifted false false b y ▸ v (calls_hashes calls_one ..)
  have h (b : Book ρ W) (x) := reads_via lifted true false b x ▸ v (calls_reads calls_one ..)
  refine ⟨h, f, fun _ _ => Law.calls_map.2 (q _),
    fun g i a c => ⟨fun K n l => ?_⟩, fun _ _ _ _ _ _ _ => trivial, fun i S a lab x => ?_⟩
  · show Law.Spends _ (planWith _ _ _ _ _ _ _ _) _ _
    unfold planWith
    split_ifs with o
    · refine Law.spends_bind.2 (Law.spends_of_calls (f ..) (Nat.zero_le _) fun tr m hm => Law.spends_bind.2
        (Law.spends_of_calls (slots_via lifted .. ▸ v (calls_slots calls_one ..)) (Nat.zero_le _) fun sl m' hm' => ?_))
      have : ∀ D, unplanned (K.planned g ⟨a.n, a.S, c, sl, B.take 64 tr, D⟩) < unplanned K := fun D => Finset.card_lt_card
        ⟨fun n h => by simp only [Finset.mem_filter, Kept.planned, List.map_cons, List.mem_cons, not_or] at h ⊢; exact ⟨h.1, h.2.2⟩,
          fun h => by simpa [Kept.planned] using h (Finset.mem_filter.2 ⟨Finset.mem_univ _, o.2⟩)⟩
      exact ⟨by have := this 0; show 1 ≤ m'; omega, fun d => by have := this (d.getD 0); show _ ≤ m' - 1; dsimp only; omega⟩
    · exact l
  · unfold opening onto summed
    exact pays_read (φ := id) (fun _ => by split_ifs; exacts [trivial, calls_sample _]) fun _ _ => rfl
theorem _root_.Rime.Mldsa87.Share.opens (T : Tools) (K : Kit.All) : Opens := fun ρ W C' A _ v N hv hN => by
  have one (k) (z : Low ρ W) : Weigh (· matches .ask ..) k (lifted z) (profile k) := by
    rcases lifted_cases z with ⟨v, e⟩ | ⟨p, d, w, φ, e⟩ | ⟨b, e⟩ <;> rw [e]
    exacts [trivial, ⟨rfl, by unfold profile; omega, fun _ => trivial⟩, weigh_side _ (by unfold profile; omega)]
  have few (z : Low ρ W) : Law.Calls (onBelow (· matches .ask ..)) (lifted z) 1 := by
    rcases lifted_cases z with ⟨v, e⟩ | ⟨p, d, w, φ, e⟩ | ⟨b, e⟩ <;> rw [e]
    exacts [trivial, ⟨le_rfl, fun _ => trivial⟩, calls_one _]
  have h₁ := fun (b : Book ρ W) x k => weigh_reads (one k) (fun _ _ _ => weigh_side _ le_rfl) (fun _ _ _ => weigh_side _ le_rfl) false b x
  have h₂ := fun (b : Book ρ W) y k => weigh_hashes (one k) false b y
  have sends := (T.passes _ _ _ _ _ _ _ _ _ _ _ _ (relay_profile C' true true opening h₁ h₂)).2.1 A W.qC
    ((T.owns _ _ _ _ _ _ _ _ (relay C' true true opening) isOra _ A N hN).2.1 _ _ (relay_budget quiet_opening C' true true N)) ()
  have h := K.activates (Fin W.qC) (Option Dig) Dig (Rest ρ) Rest.Ans ((relay C' true true opening).run A) (v.under profile (mine ρ N))
    W.qC false (cast (congrArg (Gains.Bounds _ · _) (funext fun c => by cases c <;> rfl)) (relay_gains C' true true opening A h₁ h₂
      (few_over (dig := opened) few (fun _ _ => ⟨Nat.zero_le _, fun _ => trivial⟩) (fun _ _ _ _ _ _ => calls_summed ..) _ _) T hN hv))
    (by convert sends using 2 with c; cases c <;> rfl)
  rw [Bool.not_false, through C' A false T, through C' A true T, show Fintype.card Dig = 2 ^ 512 from card_bytes 64] at h
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using near_two h
end Rime.Mldsa87.Share.Open
