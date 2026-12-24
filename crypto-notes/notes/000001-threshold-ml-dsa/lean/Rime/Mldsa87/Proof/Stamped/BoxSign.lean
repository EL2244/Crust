import Rime.Mldsa87.Proof.Stamped.BoxSignTie
noncomputable section
namespace Rime.Mldsa87.Share.Over
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
open Rime.Mldsa87.Stamped (Req Batch)
variable {ρ : Row} {W : World ρ.n} {C' : PieceSet (Gs ρ W)} {g j : Table ρ W} {b : Book ρ W}
theorem hashAt_base {y} (h : b.over y = none) : hashAt g true true b y = g.f y := by simp only [hashAt, hashes, h, if_true]; rfl
theorem length_bytes {n : ℕ} (x : B n) : x.bytes.length = n := List.length_ofFn
theorem uncovered {y : Bytes} (h : y.length = 64) : b.over y = none := List.find?_eq_none.2 fun P _ m => by
  have := congrArg List.length (of_decide_eq_true m).2.1
  simp [length_bytes, h] at this
theorem pickAt_base {filt x} (h : b.over x = none) : pickAt (hashAt g true true b) filt x = pickAt g.f filt x := by
  unfold pickAt; rw [hashAt_base h, hashAt_base (uncovered (length_take _))]
theorem readAt_under {D P} (h : b.under D = some P) (mu) : readAt g true b (.session D mu) = g (.ct P.n mu) ∧
    (∀ k, readAt g true b (.digits D mu k) = g (.digits P.n mu k)) ∧ ∀ k, readAt g true b (.offset D mu k) = g (.offset P.n mu k) := by
  simp only [readAt, reads, h, if_true]; exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
theorem take_point (A : Mat) (hidden : ℕ) (mu : Dig) (V) : (Stamped.pointAt A hidden mu V).take 64 = mu.bytes :=
  List.take_left' (length_bytes mu)
attribute [local irreducible] low narrow B.take take readAt hashAt accept aim cells
theorem asked_sign (i l free u sd ctr ctx M) : Asked C' g j i l free (.sign u sd ctr ctx M) := by
  intro s a t G E k F F' live tie hG hE dead le
  obtain ⟨hA, -, -, -, U⟩ := live.tidy.named G hG
  have idle := le (none, []) _ _ _ fun _ => tie.idle i l
  have lk := tie.links (i, l)
  rcases e₀ : s.links (i, l) with ⟨off, _ | ⟨x, _ | c⟩⟩ <;> rw [e₀] at lk idle <;> rw [lk] at idle ⊢
  · exact (avg_pure ..).trans_le (idle.trans (le_of_eq_of_le (by rfl) (avg_pure (_, t) _).ge))
  · exact (avg_pure ..).trans_le (idle.trans (le_of_eq_of_le (by rfl) (avg_pure (_, t) _).ge))
  have e' : (s.links (i, l)).other = some (x, some c) := by rw [e₀]
  by_cases hu : x.u = u ∧ ctx.length ≤ 189 ∧ M.length ≤ ρ.most
  swap
  · simp only [step, request, strip, Option.map]
    rw [if_neg hu, if_neg (show ¬ ((bodiless x).u = u ∧ _) from hu)]
    exact (avg_pure ..).trans_le (idle.trans (le_of_eq_of_le (by rfl) (avg_pure (_, t) _).ge))
  obtain ⟨rfl, hl⟩ := hu
  obtain ⟨l₁, l₂, l₃, l₄, left⟩ := left_sign g G i E k x c sd ctr ctx M (roomOf s.base G.gid free) (commits s.base.log) off s.kept hl
  have right := right_sign C' g j a G i E k x c sd ctr ctx M (t := t) (tie.book ▸ tie.books.ready) (roomOf s.base G.gid free) off hl
  have hct : (contentAt g G s.kept.book x c sd ctr ctx M).ct = readAt g true s.kept.book
    (.session (contentAt g G s.kept.book x c sd ctr ctx M).D (contentAt g G s.kept.book x c sd ctr ctx M).mu) := rfl
  simp only [tie.book] at left right
  generalize contentAt g G s.kept.book x c sd ctr ctx M = e at left right hct
  obtain ⟨J, hJ⟩ : ∃ J, J = jobOf g G i E k s.kept.book x c e := ⟨_, rfl⟩
  rw [← hJ] at left right
  obtain ⟨rfl, rfl, rfl, hS, hb, ct⟩ : J.i = i ∧ J.E = E ∧ J.key = k ∧ J.S = x.S ∧ J.body = x.body ∧ J.ct = e.ct := by
    rw [hJ]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [left]
  erw [right]
  have gone {r lg L A} (sub : ∀ y ∈ s.kept.signed, y ∈ L) (asked : ∀ n ∈ A, n ∈ L.map (·.2.1.n)) :
      F ((r, []), after s J.i l ⟨off, none⟩ [] { s.kept with log := lg, signed := L }) ≤
        F' ((r, []), later a a J.i l ⟨off, none⟩ [], { t with book := { t.book with asked := A } }) :=
    le _ _ _ _ fun _ => tie.more J.i l (k := ⟨off, none⟩) (k' := ⟨off, none⟩) rfl (by simp) [] (by simp)
      (K := { s.kept with log := lg, signed := L }) rfl rfl rfl sub asked
  have more (n) (m : n ∈ t.book.asked) : n ∈ ((J.i, x, c, e) :: s.kept.signed).map (·.2.1.n) :=
    List.mem_cons_of_mem _ (tie.books.asked n m)
  by_cases main : Passes g G s.kept.book x c sd ∧ low ρ.wb e.ct ∧ narrow J.d ∧ (roomOf s.base G.gid free).bind e.ct
  swap
  · rw [if_neg main, avg_pure]
    split_ifs with h₁ h₂ h₃
    · exact absurd ⟨h₁, h₂, h₃⟩ main
    · exact (avg_pure ..).trans_le (gone (fun _ => List.mem_cons_of_mem _) more)
    · exact (avg_pure ..).trans_le (gone (fun _ => List.mem_cons_of_mem _) more)
    · exact (avg_pure ..).trans_le (gone (fun _ => id) tie.books.asked)
  rw [if_pos main.1, if_pos main.2.1, if_pos main.2.2, if_pos main]
  by_cases HF : Facts g s.kept.book ((J.i, x, c, e) :: s.kept.signed)
  swap
  · refine (Share.avg_zero _ fun r hr => dead _ _ fun lv => HF ?_).trans_le bot_le
    obtain ⟨stop, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    cases stop
    · obtain ⟨y, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      obtain ⟨bk, -, sg⟩ := J.after_same g z { s.kept with log := l₄, signed := (J.i, x, c, e) :: s.kept.signed }
      simpa only [after, bk, sg] using facts lv hG
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
      exact facts lv hG
  obtain ⟨tk, body⟩ := tie.books.linked _ _ _ e'
  have r : Fits g G s a t J x c e := ⟨tie.books, U, HF, hS, ct, tk,
    mem_sdiff.2 ⟨(U.link _ _ _ _ e').2.1, live.tidy.honest _ (by rw [hE]; rfl)⟩⟩
  have hE' : t.shares J.i = some J.E := by rw [(tie.shares _).1, hE]; rfl
  have room := r.room G.gid free main.2.2.2
  suffices ∃ sum next, run C' g j (J.asks s.kept.book x.n e) t = J.reply t x.n sum next ∧
      (∀ u, J.law g s.kept.sent u = J.other g a (sum u) u) ∧
      (∀ u z, (∀ k, (z k).isSome = J.flag u k) → Tie g (after s J.i l ⟨off, none⟩ (J.notes e.msg z)
        (J.after g z { s.kept with log := l₄, signed := (J.i, x, c, e) :: s.kept.signed }))
        (later a { a with sent := J.noted g a z } J.i l ⟨off, none⟩ (J.notes e.msg z)) (next u)) by
    obtain ⟨sum, next, asks, law, tied⟩ := this
    rw [asks, run_closes, mean_bind, mean_bind]
    refine Share.avg_le_avg _ fun stop _ => ?_
    cases stop
    swap
    · exact (avg_pure ..).trans_le ((gone (fun _ => List.mem_cons_of_mem _) fun n m =>
        (mem_insert.1 m).elim (fun q => q ▸ List.mem_cons_self) (more n)).trans (le_of_eq_of_le (by rfl) (avg_pure (_, _) _).ge))
    simp only [Bool.false_eq_true, if_false, mean_bind, mean_map, law, ← hS, ← ct]
    exact Share.avg_le_avg _ fun u _ => Share.avg_le_avg _ fun z hz => le _ _ _ _ fun _ => tied u z (other_support hz)
  cases hP : s.kept.book.under e.D with
  | none =>
    refine ⟨_, J.nextOff t x.n, ?_, r.lawOff hP, fun u z hz => ?_⟩
    · rw [Job.asks, hP]
      exact box_askOff C' g j J (r.mayOff hP room) hE' (body.trans hb.symm) fun k y m => by
        rw [hJ] at m; simp only [jobOf, picksAt] at m; exact (pickAt_spec (Option.mem_def.1 m)).2.2.2
    · refine tie.after J.i l (by rfl) _ (by rw [(J.after_same g z _).1]; exact tie.book) ?_
      exact r.answered hz (by simp [hP]) l off (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (b := t.book.note x.n (.inr J.ct) (J.flag u))
        (bares := t.bares) ⟨rfl, rfl, rfl, rfl, by rw [nameOf, hP, ← ct]; rfl⟩
        (fun _ _ => rfl) (by simp [hP]) fun _ => .inl
  | some P =>
    obtain ⟨sl, slot, hsl, total, mates⟩ := tie.books.slots P (under_mem hP).1
    obtain ⟨pS, -, pt, named⟩ := HF.mate List.mem_cons_self hP
    obtain ⟨r₁, r₂, r₃⟩ := readAt_under (g := g) hP e.mu
    have hd : J.d = fun k => g (.digits P.n e.mu k) := by rw [hJ]; exact funext r₂
    have hp : J.p = fun k => pickAt g.f ρ.filt (spot g t.A P e.mu k) := by
      rw [hJ, tie.A.2, ← hA]; funext k
      simp only [jobOf, picksAt, digitsOf, r₂, r₃, pt]
      exact pickAt_base (HF.clear List.mem_cons_self _)
    have spots : ∀ P' ∈ s.kept.book.under e.D, ∀ k, ∀ y ∈ J.p k, y.point = spot g s.base.A P' e.mu k := fun P' q k y m => by
      cases hP.symm.trans q
      rw [hp, tie.A.2] at m; exact (pickAt_spec m).1
    refine ⟨_, J.nextOn t x.n sl (.inl (P.n, e.mu)) (spot g t.A P e.mu), ?_, r.lawOn hP hsl mates, fun u z hz => ?_⟩
    · rw [Job.asks, hP]
      exact box_ask C' g j J (r.may hP mates slot room) named ⟨r₁ ▸ hct ▸ main.2.1, main.2.2.1⟩ hE' (hsl.trans (pS.symm.trans hS.symm))
        (body.trans hb.symm) total hd hp
    · refine tie.after J.i l (by rfl) _ (by rw [(J.after_same g z _).1]; exact tie.book) ?_
      refine r.answered hz spots l off (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
        (b := t.book.give x.n sl (.inl (P.n, e.mu)) (J.flag u) (spot g t.A P e.mu)) (bares := update t.bares x.n J.plain)
        ⟨rfl, rfl, rfl, rfl, by rw [r.named hP]; rfl⟩
        (fun _ h => update_of_ne h ..) (fun _ => update_self ..) fun y m => ?_
      refine (List.mem_append.1 m).symm.imp_right fun m => ?_
      obtain ⟨k, w, rfl⟩ := List.mem_map.1 m
      rw [tie.A.2]
      exact ⟨take_point .., r.given hz spots hP hsl mates (of_decide_eq_true (List.mem_filter.1 w).2)⟩
end Rime.Mldsa87.Share.Over
