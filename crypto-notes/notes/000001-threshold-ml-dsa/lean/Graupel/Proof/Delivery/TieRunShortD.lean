import Graupel.Proof.Delivery.TieRunShortC
import Graupel.Proof.Delivery.TieRunShortE
import Graupel.Proof.Delivery.TieRunShortR
open Common Graupel.Control
/-! # Graupel: the plain probe holds in the run whenever the short program says so -/
noncomputable section
namespace Graupel.Luck.Tie
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Live
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {g : (z : Oracle) → z.Ans} {h : (c : PrfCall) → c.Ans} {t : Task}
  {κ : Keys} {u : Party → Seed} {co : Fin (T - 1) → RQ} {a : Attempt} {msg : Bytes} {C : Finset Party} {I : Finset Attempt}
  (K : Party × Party → Key)

/-- The tests of FIPS 204 on an attempt are those on the response in the clear, for shares with the same sums. -/
theorem fits_of {F' : Primitives E} {s : Scene E} {y : Party → Pair} {P : Party → Vec 6 Fq} {j : Fin 16}
    (key : s.κ.table.t = _root_.Common.image s.κ.table.A s.κ.s) (e₁ : ∑ i ∈ s.S, (s.kept i).y = ∑ i ∈ s.S, modq (y i).1)
    (e₂ : ∑ i ∈ s.S, s.narrow F' i = ∑ i ∈ s.S, modq (y i).2) (ew : s.w = wClear s.S s.κ.table.A y P)
    (ek : s.k = rankedOffset s.κ.table.A s.w j) (fits : (responseClear s.S s.κ.table.A s.κ.s y P j s.c).Fits) : s.Fits F' := by
  have seed (ρ ρ' A t1) : hint ⟨ρ, A, t1⟩ = hint ⟨ρ', A, t1⟩ := rfl
  delta responseClear Response.Fits at fits
  delta Scene.Fits Table.pk
  dsimp only at fits ⊢
  rw [e₁, e₂, ek, ew, key, seed _ anyTable.ρ]
  exact fits

theorem block_at (has : t.Has a) : (sBlocks F T N g h t κ u)[a.val / 7]? =
    some (E.eval κ.table (sStreams F T N g h t κ u ⟨a.val / 7, by omega⟩)) := by
  have lt : a.val / 7 < t.extra.val + 1 := by have : a.val < 7 * (t.extra.val + 1) := has; omega
  rw [sBlocks, List.getElem?_ofFn, dif_pos lt]
  rfl

theorem sure_probe {r : Record} {w : Conf F T N} {view : Digest} (good : ∀ j ∈ t.signers, j ∉ C) (inside : a ∈ I) (has : t.Has a)
    (key : κ.table.t = _root_.Common.image κ.table.A κ.s)
    (told : ToldAt (fixedPrims F C K h) T N g (dealtAt F T N κ co) t I msg u (sBlocks F T N g h t κ u) r w view)
    (rid : r.rid = sRid F T N g h t κ u) (ev : shortEv F T N g h t κ u co a msg) :
    Sure g ((plainProbe F T N κ t r w a).via (settleCalls h)) (· = true) := by
  obtain ⟨right, -, ⟨j₀, c⟩, pick, acc, fits⟩ := ev
  obtain ⟨j₁, first, e⟩ := Option.map_eq_some_iff.1 pick
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  obtain ⟨ct, picks⟩ : ∃ ct, r.picks a = some (sW F T N g h t κ u co a,
      rankedOffset κ.table.A (sW F T N g h t κ u co a) j₁, ct, sChallenge F T N g h t κ u co a msg j₁) := by
    have e := told.picks a inside _ (block_at has)
    dsimp only at e
    rw [rid, maskedW_eq K good] at e
    delta sChallenge at first ⊢
    delta offsetOf at e
    dsimp only [dealtAt] at e
    rw [first] at e
    exact ⟨_, e⟩
  obtain ⟨v', values⟩ : ∃ v', r.values a = some v' := Option.isSome_iff_exists.1 (by rw [told.values a, picks]; rfl)
  obtain ⟨kept, ek⟩ : ∃ kept : Party → Kept E, kept = fun j => keptOf (fixedPrims F C K h)
    ((dealtAt F T N κ co).state E T N j).secrets t.signers (u j) (sRid F T N g h t κ u) a
    (E.eval κ.table (sStreams F T N g h t κ u ⟨a.val / 7, by omega⟩)) := ⟨_, rfl⟩
  have held j (m : j ∈ t.signers) : ∃ live, State.run (w.state j) 1 = .told t r.rid view live ∧
      live a = some (kept j, ct, sChallenge F T N g h t κ u co a msg j₁) := by
    refine ⟨_, told.run j m, ?_⟩
    dsimp only [keptAt]
    rw [if_pos inside, made, block_at has, Option.map_some, Option.map_some, committed_kept, picks, rid, ek]
    rfl
  have string j : (kept j).string = u j := by rw [ek]; rfl
  have block j : (kept j).block = E.eval κ.table (sStreams F T N g h t κ u ⟨a.val / 7, by omega⟩) := by rw [ek]; rfl
  have wide j (m : j ∈ t.signers) : (kept j).y = modq (sShares F T N g h t κ u co a j).1 := by
    rw [ek, ← nonceShare_eq K good m]; dsimp only [keptOf]
  refine Sure.via (g := fun | .inl c => h c | .inr z => g z) (by rintro (_ | _) <;> exact rfl) ?_
  unfold plainProbe
  rw [picks, values]
  dsimp only
  refine sure_skip fun B => Sure.bind (sure_each (P := fun j (x : Option (Use.Coins .narrowNoise)) => j ∈ t.signers →
    x = some (h ((j, j), .coins j (u j) .narrowNoise ⟨sRid F T N g h t κ u, a, 0⟩))) fun j => ?_) fun got hg => ?_
  · by_cases m : j ∈ t.signers
    swap; exact sure_all _ fun _ n => absurd n m
    obtain ⟨live, run, has⟩ := held j m
    rw [run]
    dsimp only
    rw [has]
    dsimp only
    rw [string, rid]
    exact fun _ => rfl
  refine sure_pure.2 (decide_eq_true ⟨right, kept, sStreams F T N g h t κ u ⟨a.val / 7, by omega⟩, view,
    fun j m => ⟨block j, held j m⟩, acc, fits_of key (sum_congr rfl wide) (sum_congr rfl fun j m => ?_) rfl rfl fits⟩)
  have e : phaseShare ((dealtAt F T N κ co).state E T N j).secrets = phaseShare (dealt F T N κ co 0 j) := rfl
  delta Scene.narrow Scene.coins Scene.block sShares realShares withCoins
  dsimp only
  rw [hg j m, told.secrets j m, e, Option.getD_some]

/-- After step B1, the rest of the run ends with a probe that holds. -/
theorem sure_rest {r : ByParty Output} {w : Conf F T N} (few : #C < T) (many : T ≤ #t.signers)
    (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C) (any : I.Nonempty) (has : ∀ a ∈ I, t.Has a) (inside : a ∈ I)
    (key : κ.table.t = _root_.Common.image κ.table.A κ.s)
    (began : Began1 (fixedPrims F C K h) T N g t t.signers.toList u ((dealtAt F T N κ co).start F C) r w)
    (ev : shortEv F T N g h t κ u co a msg) :
    Sure g (((prepRest F T N t r >>= fun b => (b, ·) <$> Control.round F T N 1 (.inl (.sign (request T N κ.table.pk t b.1 I msg)))
        t.signers.toList) >>= tailK F T N κ.table.pk t I msg).serve (hostOf F (fixedPrims F C K h) T N) (w, ()) >>= fun y =>
      (plainProbe F T N κ t y.1 y.2.1 a).via (settleCalls h)) (· = true) := by
  have bad j m := (good j m).2
  have start := shape_start (F := F) (T := T) (N := N) (C := C) (dealtAt F T N κ co)
  have len : t.signers.toList.length ≤ 128 := by simpa using card_le_univ t.signers
  have after : AfterB1 (fixedPrims F C K h) T N g (C := C) (dealtAt F T N κ co) t u r w :=
    ⟨⟨began.pub, by have := start.short; have := began.len; omega, fun i => (began.corrupt i).trans (start.corrupt i),
      fun i run c s => (began.started i run c s).elim (fun s => (start.started _ _ _ s).elim) fun e => e.2⟩,
      fun j m => began.yes j (mem_toList.2 m), fun j m => (began.no j (mt mem_toList.1 m)).1⟩
  have run : Serves F (fixedPrims F C K h) T N g ((prepRest F T N t r >>= fun b => (b, ·) <$>
      Control.round F T N 1 (.inl (.sign (request T N κ.table.pk t b.1 I msg))) t.signers.toList) >>= tailK F T N κ.table.pk t I msg) w
      fun y => ∃ view, ToldAt (fixedPrims F C K h) T N g (dealtAt F T N κ co) t I msg u (sBlocks F T N g h t κ u) y.1 y.2 view ∧
        y.1.rid = sRid F T N g h t κ u := by
    refine Serves.bind (serves_requested (dealtAt F T N κ co) few many good any has after) ?_
    rintro ⟨⟨⟨rid, x⟩, r⟩, w⟩ done
    dsimp only at done ⊢
    rw [blocksOf_eq K bad, batchId_eq K bad] at done
    obtain failed | ⟨sh, rfl, no, view, batch, opened⟩ := done
    · exact (failed (List.forall_mem_ofFn_iff.2 fun b => ev.2.1 _ (Nat.le_of_lt_succ b.2))).elim
    · exact serves_tail (dealtAt F T N κ co) few many good any has sh no batch opened
  exact Sure.bind run fun y ⟨view, told, rid⟩ => sure_probe K bad inside (has a inside) key told rid ev
end Graupel.Luck.Tie
