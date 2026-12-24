import Ml87.Glaze.Centred.Proof.Plants.CommitsDraw
-- A copy of `Glaze.Centred.Proof.Plants.Commits` at the constants of ML-DSA-87.
/-! # Honest commitments are uniform, and coins and fresh strings are drawn when they open -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Commit
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α β : Type}
variable {C : Finset (Party Γ.ρ)} {test : ℕ → Pair → Prop} {U : PieceSet Γ.ρ} {n : Numbers} {Qr : ℕ} {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32} {X : Fin R → Full Γ}
  {ω : Hid Γ} {m m' : Mach π D R} {s s' : Held Γ} {T T' T₁ T₁' : Table π Γ R₀} {Q : ℕ}
variable {b : Notes π Γ.ρ} {o : Outer D R}

/-- At a corrupt place the tables agree. -/
theorem Tie.corrupt (h : Tie ω m s T T') (tidy : Tidy C m b) (fine : b.Fine C 5) (ex : Extra C m) {l} (hl : l ∈ C) :
    (∀ c, shown T (.coin l c) = shown T' (.coin l c)) ∧ ∀ sid x, shown T (.commit sid l x) = shown T' (.commit sid l x) := by
  refine ⟨fun c => h.rest (.pub (.coin l c)) ?_, fun sid x => h.rest (.pub (.commit sid l x)) ?_⟩ <;>
    rintro (⟨y, w, e⟩ | ⟨_, y, _, w, e⟩) <;> cases e
  exacts [ex.2 y w.1 hl, (owned tidy fine w.1).2.1 hl]

/-! ## The coin -/
variable (C) in
def numbered (sid : Dig) (cms : Party Γ.ρ → Dig) (m : Mach π D R) (S : Tab (Ora₅.Ans (π := π) (ρ := Γ.ρ))) : Mach π D R :=
  if h : m.Full C sid cms ∧ m.number sid = none ∧ m.count < R then
    let run (G : Finset (Party Γ.ρ)) := (anyOf (· ∈ G \ C)).bind fun l => (m.opened sid l).map fun y => (l, y.2)
    { m with
      count := m.count + 1, number := update m.number sid (some ⟨m.count, h.2.2⟩)
      coins := update m.coins sid fun l => (m.opened sid l).elim ((anyOf fun c => ∃ y ∈ run univ, S (.coin l c) = some (y.2.cms l)).getD 0) (·.1) }
  else m
theorem val_numbering {j} (h : j ≤ 2) (sid cms F) :
    val (under test C n Qr 5 z u X) early₁ (numbering C U j X sid cms m) F ((b, T), o) = F (numbered C sid cms m (shown T), (b, T), o) := by
  rw [numbering, numbered]; split
  · simp only [show ¬ 3 ≤ j by omega, if_false, val_seq, val_pure]; exact val_peek _
  · exact val_pure _
theorem numbered_lower {sid cms S S'} (h : ∀ l ∈ C, ∀ c, S (.coin l c) = S' (.coin l c)) : numbered C sid cms (lower m s) S = lower (numbered C sid cms m S') s := by
  rw [numbered, numbered]
  by_cases c : m.Full C sid cms ∧ m.number sid = none ∧ m.count < R
  · rw [dif_pos c, dif_pos (by exact c)]
    refine congrArg (fun x => lower { m with count := m.count + 1, number := update m.number sid (some ⟨m.count, c.2.2⟩), coins := update m.coins sid x } s) (funext fun l => ?_)
    by_cases hl : l ∈ C
    · simp only [h l hl]; rfl
    · obtain ⟨y, e, -⟩ := c.1 l hl
      rw [show (lower m s).opened sid l = some y from e, show m.opened sid l = some y from e]; rfl
  · rw [dif_neg c, dif_neg (by exact c)]
theorem keeps_numbered (same : Same s m) (ex : Extra C m) (sid cms S) : Keeps C m s (numbered C sid cms m S) s := by
  rw [numbered]; split <;> exact ⟨same, fun _ => ⟨rfl, rfl⟩, rfl, rfl, rfl, fun _ _ _ => .rfl, ex.1, ex.2, ex.3⟩
def opens (m : Mach π D R) (i : Party Γ.ρ) (r : Run π Γ.ρ) (c : Dig) : Mach π D R := { m with opened := update m.opened r.sid (update (m.opened r.sid) i (some (c, r))) }
theorem tie_coin {i c} {r : Run π Γ.ρ} (h : Tie (setCoin (i, r.cm) ω c) m s T T') (w : Waits m (i, r.cm)) (new : m.opened r.sid i = none) :
    Tie ω (opens m i r c) s T (update T' (.pub (.coin i c)) (some r.cm)) := by
  have at' := h.coin _ w
  rw [(coin_lens _).1] at at'
  have waits {y} : Waits (opens m i r c) y ↔ Waits m y ∧ y ≠ (i, r.cm) := by
    refine ⟨fun d => ⟨⟨d.1, fun sid x hx => d.2 sid x ?_⟩, fun e => d.2 r.sid (c, r) (by simp [opens, e]) (by rw [e])⟩, fun d => ⟨d.1.1, fun sid x hx => ?_⟩⟩
    · by_cases a : sid = r.sid
      · subst a
        have : y.1 ≠ i := fun e => by rw [e, new] at hx; cases hx
        simpa [opens, update_of_ne this] using hx
      · simpa [opens, update_of_ne a] using hx
    · by_cases a : sid = r.sid
      · subst a
        by_cases e : y.1 = i
        · obtain rfl : (c, r) = x := by simpa [opens, e] using hx
          exact fun a => d.2 (Prod.ext e a.symm)
        · exact d.1.2 _ x (by simpa [opens, update_of_ne e] using hx)
      · exact d.1.2 _ x (by simpa [opens, update_of_ne a] using hx)
  refine ⟨h.same, fun y d => ?_, fun sid y x d => ?_, fun p d => ?_⟩
  · obtain ⟨d, ne⟩ := waits.1 d
    have := h.coin y d
    rw [show (setCoin (i, r.cm) ω c).1 y = ω.1 y from update_of_ne ne ..] at this
    have ne' : Low.pub (R₀ := R₀) (.coin y.1 (ω.1 y)) ≠ .pub (.coin (π := π) i c) := fun e => by
      simp only [Low.pub.injEq, Ora₅.coin.injEq] at e
      exact ne (Prod.ext e.1 (Option.some.inj (this.2.1.symm.trans (by rw [e.1, e.2]; exact at'.2.1))))
    rwa [update_of_ne ne']
  · rw [update_of_ne (by simp)]; exact h.com sid y x d
  · by_cases e : p = .pub (.coin i c)
    · rw [e, update_self]; exact at'.2.1
    rw [update_of_ne e]
    refine h.rest p ?_
    rintro (⟨y, a, rfl⟩ | ⟨sid, y, x, a, rfl⟩)
    · have ne : y ≠ (i, r.cm) := fun a => e (by rw [a, (coin_lens _).1])
      exact d (.inl ⟨y, waits.2 ⟨a, ne⟩, by rw [show (setCoin (i, r.cm) ω c).1 y = ω.1 y from update_of_ne ne ..]⟩)
    · exact d (.inr ⟨sid, y, x, a, rfl⟩)
variable (C U X) in
def closing (j : ℕ) (i : Party Γ.ρ) (r : Run π Γ.ρ) (c : Dig) (m : Mach π D R) : Code π D R (Dig × Mach π D R) :=
  stopIf ((opens m i r c).Full C r.sid r.cms ∧ R ≤ m.count) false >>= fun _ => (c, ·) <$> numbering C U j X r.sid r.cms (opens m i r c)
theorem val_closing {j} (h : j ≤ 2) (i r c F) : val (under test C n Qr 5 z u X) early₁ (closing C U X j i r c m) F ((b, T), o) =
    if (opens m i r c).Full C r.sid r.cms ∧ R ≤ m.count then 0 else F ((c, numbered C r.sid r.cms (opens m i r c) (shown T)), (b, T), o) := by
  rw [closing, val_seq, stopIf]; split
  · rw [stop, val_map, val_call]; simp [world, early₁, ind]
  · rw [val_pure, val_map, val_numbering h]
theorem coin_one (i rn r) : acting test C U 1 z X i rn (.coin r) m = closing C U X 1 i r (m.secrets (i, r.cm)).coin m := by
  simp only [acting, show ¬ 2 ≤ 1 by omega, if_false, pure_bind]; rfl
theorem coin_two (i rn r) : acting test C U 2 z X i rn (.coin r) m =
    sample (Common.unif Dig) >>= fun c => write (.coin i c) r.cm >>= fun _ => closing C U X 2 i r c m := by
  simp only [acting, le_refl, if_true, pure_bind, bind_assoc]; rfl
theorem steps_coin (i rn r) : Steps (D := D) C test U n Qr z u X Q (.act i rn (.coin r)) := fun k ⟨m, ⟨b, T'⟩, o⟩ _ good al => by
  obtain ⟨⟨tidy, fine⟩, ex, -⟩ := id good
  obtain ⟨-, hi, own, new, -⟩ := al
  refine ⟨1, le_add_left one_le_two, 0, zero_le, fun f A ahead => ?_⟩
  have w : Waits m (i, r.cm) := ⟨(owned tidy fine own).1, fun sid x hx (e : x.2.cm = r.cm) => by
    obtain rfl := (owned tidy fine own).2.2 sid (e ▸ (tidy.opened _ _ _ hx).2.1)
    exact clash new hx⟩
  simp only [run, go, answer, coin_one, coin_two, val_map, val_seq, val_sample, add_zero, val_closing one_le_two]
  rw [redraw_coin (i, r.cm)]
  refine mean_mono _ fun c _ => le_trans ?_ (val_write (p := .coin i c) trivial _ _).ge
  rw [val_closing le_rfl]
  by_cases full : (opens m i r c).Full C r.sid r.cms ∧ R ≤ m.count
  · refine (mean_le _ fun ω _ => peak_le fun s T tie => le_of_eq ?_).trans (zero_le (a := _))
    obtain rfl : (s (i, r.cm)).coin = c := (tie.coin _ w).1.trans (update_self ..)
    exact if_pos full
  rw [if_neg full]
  refine mean_mono _ fun ω _ => peak_le fun s T tie => ?_
  obtain rfl : (s (i, r.cm)).coin = c := (tie.coin _ w).1.trans (update_self ..)
  refine (if_neg full).trans_le ?_
  have tie' := tie_coin tie w new
  have ex' : Extra C (opens m i r (s (i, r.cm)).coin) := ⟨ex.1, ex.2, ex.3⟩
  have keep := keeps_numbered tie'.same ex' r.sid r.cms (shown (update T' (.pub (.coin i (s (i, r.cm)).coin)) (some r.cm)))
  refine ahead.2 ω (_, _, _, o) _ (.inr ⟨s, numbered_lower (m := opens m i r (s (i, r.cm)).coin) fun l hl c => ?_, rfl, rfl, tie'.keep keep tie'.level⟩) ⟨keep.extra, keep.tossed ▸ le_self_add, ?_, ?_⟩
  · exact (tie'.rest (.pub (.coin l c)) (by rintro (⟨y, a, e⟩ | ⟨_, y, _, a, e⟩) <;> cases e; exact ex.2 y a.1 hl))
  · refine (Set.encard_le_encard (t := insert (i, (s (i, r.cm)).coin) (coins T')) fun x hx => ?_).trans (Set.encard_insert_le ..)
    by_cases d : x = (i, (s (i, r.cm)).coin)
    · exact .inl d
    · exact .inr (by simpa only [coins, Set.mem_ofPred_eq, update_of_ne (show Low.pub (.coin x.1 x.2) ≠ .pub (.coin i _) by simpa [Prod.ext_iff] using d)] using hx)
  · refine le_trans ?_ le_self_add
    rw [add_zero]
    gcongr
    exact fun p hp => ⟨fun e => hp.1 ((update_of_ne (by simp) ..).trans e), (congrFun keep.made _).symm.trans hp.2⟩

/-! ## The opening -/
variable (C) in
def fixed (r : Run π Γ.ρ) (m : Mach π D R) (S : Tab (Ora₅.Ans (π := π) (ρ := Γ.ρ))) : Mach π D R := if m.echo r.sid = none then { m with
  echo := update m.echo r.sid (some (r.coms, fun l => if l ∈ C then (anyOf fun x => S (.commit r.sid l x) = some (r.coms l)).getD 0 else 0))
  parts := update m.parts r.sid (some fun l => ((m.secrets (l, (m.owner (r.sid, l)).getD 0)).op.1, (m.secrets (l, (m.owner (r.sid, l)).getD 0)).op.2.1)) } else m
theorem val_fixing {j} (h : j ≤ 2) (r F) :
    val (under test C n Qr 5 z u X) early₁ (if m.echo r.sid = none then fixing C U j X r m else pure m) F ((b, T), o) = F (fixed C r m (shown T), (b, T), o) := by
  rw [fixed]; split
  · simp only [fixing, show ¬ 4 ≤ j by omega, if_false, val_seq, val_pure]; exact val_peek _
  · exact val_pure _
theorem fixed_lower (same : Same s m) {r S S'} (h : ∀ l ∈ C, ∀ x, S (.commit r.sid l x) = S' (.commit r.sid l x)) : fixed C r (lower m s) S = lower (fixed C r m S') s := by
  rw [fixed, fixed]
  by_cases c : m.echo r.sid = none
  · rw [if_pos c, if_pos (by exact c)]
    refine congrArg₂ (fun x y => lower { m with echo := update m.echo r.sid (some (r.coms, x)), parts := update m.parts r.sid (some y) } s) (funext fun l => ?_)
      (funext fun l => Prod.ext (same _).2.1 (same _).2.2)
    split
    · next hl => simp only [h l hl]
    · rfl
  · rw [if_neg c, if_neg (by exact c)]
theorem keeps_fixed (same : Same s m) (ex : Extra C m) (r S) : Keeps C m s (fixed C r m S) s := by
  rw [fixed]; split <;> refine ⟨same, fun _ => ⟨rfl, rfl⟩, rfl, rfl, rfl, fun _ _ _ => .rfl, ex.1, ex.2, ?_⟩
  · intro sid p hp l cm o
    by_cases d : sid = r.sid
    · subst d
      have hp : update m.parts r.sid _ r.sid = some p := hp
      rw [update_self] at hp; cases hp
      simp only [show m.owner (r.sid, l) = some cm from o, Option.getD_some]
    · exact ex.3 sid p ((update_of_ne d ..).symm.trans (show update m.parts _ _ _ = some p from hp)) l cm o
  · exact ex.3
theorem tie_open {i run x com a} {r : Run π Γ.ρ} (h : Tie (setString (i, r.cm) ω x) m s T T') (tidy : ∀ sid, m.owner (sid, i) = some r.cm → sid = r.sid)
    (w : Holds m r.sid (i, r.cm) com) : Tie ω (m.after C (.act i run (.open r)) a) s T (update T' (.pub (.commit r.sid i (s (i, r.cm)).op)) (some com)) := by
  have at' := h.com _ _ _ w
  have holds {sid y c} : Holds (m.after C (.act i run (.open r)) a) sid y c ↔ Holds m sid y c ∧ (sid, y.1) ≠ (r.sid, i) :=
    ⟨fun d => ⟨⟨d.1, d.2.1, fun e => d.2.2 (.inr e)⟩, fun e => d.2.2 (.inl e)⟩, fun d => ⟨d.1.1, d.1.2.1, fun e => e.elim d.2 d.1.2.2⟩⟩
  refine ⟨h.same, fun y d => ?_, fun sid y c d => ?_, fun p d => ?_⟩
  · rw [update_of_ne (by simp)]; exact h.coin y d
  · obtain ⟨d, ne⟩ := holds.1 d
    have := h.com sid y c d
    have ne' : y ≠ (i, r.cm) := fun e => ne (by subst e; rw [tidy _ d.1])
    rw [show (setString (i, r.cm) ω x).2 y = ω.2 y from update_of_ne ne' ..] at this
    rwa [update_of_ne fun e => ne (by simp only [Low.pub.injEq, Ora₅.commit.injEq] at e; rw [e.1, e.2.1])]
  · by_cases e : p = .pub (.commit r.sid i (s (i, r.cm)).op)
    · rw [e, update_self]; exact at'.2.1
    rw [update_of_ne e]
    refine h.rest p ?_
    rintro (⟨y, a, rfl⟩ | ⟨sid, y, c, a, rfl⟩)
    · exact d (.inl ⟨y, a, rfl⟩)
    · refine d (.inr ⟨sid, y, c, holds.2 ⟨a, fun n => e ?_⟩, rfl⟩)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj n
      rw [show y = (y.1, r.cm) from Prod.ext rfl (Option.some.inj (a.1.symm.trans w.1))]
theorem steps_open (i rn r) : Steps (D := D) C test U n Qr z u X Q (.act i rn (.open r)) := fun k ⟨m, ⟨b, T'⟩, o⟩ _ good al => by
  obtain ⟨⟨tidy, fine⟩, ex, -⟩ := id good
  obtain ⟨-, hi, ⟨own, -⟩, made, -, new, -⟩ := al
  refine ⟨0, Nat.zero_le _, 0, zero_le, fun f A ahead => ?_⟩
  have e (j) (m : Mach π D R) : acting test C U j z X i rn (.open r) m = (if m.echo r.sid = none then fixing C U j X r m else pure m) >>= fun m =>
      if j ≤ 1 then pure ((m.secrets (i, r.cm)).op, m) else sample (Common.unif B32) >>= fun x =>
        (fun _ => ((((m.parts r.sid).elim 0 (· i)).1, ((m.parts r.sid).elim 0 (· i)).2, x), m)) <$>
          write (.commit r.sid i (((m.parts r.sid).elim 0 (· i)).1, ((m.parts r.sid).elim 0 (· i)).2, x)) r.com := by
    simp only [acting]; split <;> rfl
  simp only [run, go, answer, e, show ¬ 2 ≤ 1 by omega, le_refl, if_true, if_false, val_map, val_seq, val_fixing le_rfl, val_fixing one_le_two, val_sample, val_pure, add_zero]
  rw [redraw_string (i, r.cm)]
  refine mean_mono _ fun x _ => le_trans ?_ (val_write (p := .commit r.sid i _) trivial _ _).ge
  refine mean_mono _ fun ω _ => peak_le fun s T tie => ?_
  have keep := keeps_fixed tie.same ex r (shown T')
  have tie' := tie.keep keep tie.level
  have w : Holds (fixed C r m (shown T')) r.sid (i, r.cm) r.com := (keep.holds ..).2 ⟨own, made, new⟩
  have op : ((((fixed C r m (shown T')).parts r.sid).elim 0 (· i)).1, (((fixed C r m (shown T')).parts r.sid).elim 0 (· i)).2, x) = (s (i, r.cm)).op := by
    obtain ⟨p, hp⟩ : ∃ p, (fixed C r m (shown T')).parts r.sid = some p := by
      rw [fixed]; split
      · exact ⟨_, update_self ..⟩
      · next c => exact Option.ne_none_iff_exists'.1 (mt (tidy.echo _).1.2 c)
    rw [hp, Option.elim_some, keep.extra.3 _ p hp i _ w.1, ← (tie'.same _).2.1, ← (tie'.same _).2.2, ← show _ = x from (tie'.com _ _ _ w).1.trans (update_self ..)]
  rw [op, fixed_lower tie.same fun l hl => (tie.corrupt tidy fine ex hl).2 _, after_lower]
  have own' (sid) : (fixed C r m (shown T')).owner (sid, i) = m.owner (sid, i) := by rw [fixed]; split <;> rfl
  refine ahead.2 ω (_, _, _, o) _ (.inr ⟨s, rfl, rfl, rfl, tie_open (C := C) (run := rn) (a := (s (i, r.cm)).op) tie' (fun sid h => (owned tidy fine own).2.2 sid (own' sid ▸ h)) w⟩)
    ⟨⟨keep.extra.1, keep.extra.2, keep.extra.3⟩, keep.tossed ▸ le_self_add, by simp [coins, update_of_ne], le_trans ?_ le_self_add⟩
  rw [add_zero]
  gcongr
  intro p hp
  have m₁ : m.made (p.1, p.2.1) = none := keep.made ▸ hp.2
  refine ⟨?_, m₁⟩
  have : update T' (.pub (.commit r.sid i (s (i, r.cm)).op)) (some r.com) (.pub (.commit p.1 p.2.1 p.2.2)) ≠ none := hp.1
  rwa [update_of_ne fun d => by simp only [Low.pub.injEq, Ora₅.commit.injEq] at d; rw [d.1, d.2.1, made] at m₁; cases m₁] at this

/-! ## The run -/
theorem steps (y : Inner π Γ) : Steps (D := D) C test U n Qr z u X Q y := by
  rcases y with y | y | _ | ⟨i, run, x⟩ | _ | _
  · exact steps_quiet trivial
  · exact (Classical.em _).elim steps_ora fun h => steps_quiet (y := .ora y) h
  · exact steps_quiet trivial
  · cases x with
    | ora y => exact (Classical.em _).elim (steps_ora' · i run) fun h => steps_quiet (y := .act i run (.ora y)) h
    | toss => exact steps_toss i run
    | coin r => exact steps_coin i run r
    | commit r => exact steps_commit i run r
    | «open» r => exact steps_open i run r
    | _ => exact steps_quiet trivial
  · exact steps_quiet trivial
  · exact steps_quiet trivial
end Commit
open Common in
theorem commits : Commits := fun _ _ _ _ _ _ _ _ _ _ _ _ _ Q _ _ _ _ hp => by
  beta_reduce; rw [worth, worth, ← mean_add_const]
  refine mean_mono _ fun X _ => (Commit.run_le Commit.steps hp).trans_eq (congrArg _ ?_)
  simp only [Commit.δ, Commit.ε, div_eq_mul_inv]; ring

end Glaze.Game.Generated.Plants
