import Refine.MoulinUnaided.Proof.Program.Top
import Refine.MoulinUnaided.Proof.CoreStream
/-! # The premises of the claims on programs cover all cases and can be met -/
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
open Classical _root_.MoulinUnaided.Layout
open _root_.MoulinUnaided.Box (Trit Tn)
open _root_.Moulin.Engine (Form Var)

theorem stream_spec [Ext] (t : toss.Coin) {i : Usize} (hi : i.val < 2 ^ 16) :
    ∃ l p, t.stream i 0#usize = moulin_core.hash.g l p := by
  have e : (1#usize <<< 16#i32 : Result Usize) ⦃ x => x.val = 2 ^ 16 ⦄ := by
    refine spec_mono (Usize.ShiftLeft_IScalar_spec _ _ (by decide) (by cases System.Platform.numBits_eq <;> simp [*])) fun x hx => ?_
    rw [hx.1]; exact Nat.mod_eq_of_lt (by scalar_tac)
  obtain ⟨x, ex, hx⟩ := spec_imp_exists e
  have a : i < x := show i.val < x.val by omega
  have b : 0#usize < x := show 0 < x.val by omega
  unfold toss.Coin.stream
  exact ⟨_, _, by simp only [ex, bind_tc_ok, massert, a, b, if_true, Std.lift]; rfl⟩
theorem tosses [Ext] : Tosses := fun toss => by
  have each (l : Fin 6) : ∃ o, ∀ i : Usize, i.val = l + 1 →
      toss.stream i 0#usize ⦃ s => ∃ f, Yields s f ∧ Wire.draw P 5895 f = o ⦄ := by
    obtain ⟨j, hj⟩ : ∃ j : Usize, j.val = l + 1 := by
      fin_cases l
      exacts [⟨1#usize, rfl⟩, ⟨2#usize, rfl⟩, ⟨3#usize, rfl⟩, ⟨4#usize, rfl⟩, ⟨5#usize, rfl⟩, ⟨6#usize, rfl⟩]
    obtain ⟨a, b, e⟩ := stream_spec toss (i := j) (by omega)
    exact ⟨_, fun i hi => by
      rw [UScalar.eq_of_val_eq (hi.trans hj.symm), e]; exact spec_mono (g_yields a b) fun s hs => ⟨_, hs, rfl⟩⟩
  choose o ho using each
  by_cases h : ∃ l, o l = none
  · exact .inr ⟨o, ho, h⟩
  · choose g hg using fun l => Option.ne_none_iff_exists'.1 fun e => h ⟨l, e⟩
    exact .inl ⟨g, fun l i hi => spec_mono (ho l i hi) fun _ ⟨f, a, b⟩ => ⟨f, a, b.trans (hg l)⟩⟩

/-- A word for each value. -/
def wordOf (x : Fp) : U64 := ⟨BitVec.ofNat _ x.val⟩
theorem wordOf_val (x : Fp) : (wordOf x).val = x.val := by
  have := x.val_lt
  exact Nat.mod_eq_of_lt (this.trans (by decide))
theorem slice_of {l : List U64} (h : l.length < 2 ^ 31) : ∃ s : Slice U64, s.val = l := ⟨.from l (below_max h).le, by simp⟩
theorem spanned {k : Kind} (a b : ℕ) (σ : Var → Fp) : Spans k ((List.range (b - a)).map fun i => wordOf (σ (varAt k (a + i)))) a b σ :=
  ⟨by simp, fun v hv h1 h2 => by
    rw [getElem!_pos _ _ (by simp; omega), List.getElem_map, List.getElem_range, Nat.add_sub_cancel' h1, varAt_place hv]
    exact wordOf_val _⟩
theorem ends {G : Moulin.Engine.Setup} (P : Placing) : ∀ f n V, Ends (steps (G := G) P none f n V)
  | 0, _, _ => rfl
  | f + 1, n, V => by
    have one {x} (h : V.Shows x) (e : x.round V.k = n) :
        (V.hear (V.order P n) (List.replicate (V.order P n).length 1)).sh x = 1 := by
      have m := MoulinUnaided.Proof.Names.mem_order (P := P).2 ⟨h, e⟩
      exact (if_pos m).trans (by rw [List.getD_eq_getElem _ _ (by simpa using List.idxOf_lt_length_of_mem m), List.getElem_replicate])
    rw [steps, Ends]
    refine ⟨⟨0, 0, List.replicate (V.order P n).length 1⟩, by simp, ?_⟩
    dsimp only
    split_ifs with c
    · exact ends P f _ _
    refine absurd ⟨fun _ _ h => (nomatch h), fun e => ⟨fun c hc => .inr (one hc e.symm), fun hk => ?_⟩, fun e hk i => ?_⟩ c
    · rw [View.goods, List.filter_eq_self.2 fun c _ => decide_eq_true (one (x := .good (.key c)) hk e.symm)]
      simp
    · rw [one (x := .cube i) hk e.symm]
      exact ⟨⟨1, one_pow 3⟩, one_ne_zero⟩
attribute [local irreducible] shownSlots in
theorem met : Met := by
  refine ⟨fun size => ?_, fun k hk h cells => ⟨?_, ?_⟩, ?_, fun G k r g => ?_⟩
  · obtain ⟨p, hp⟩ : ∃ p, ParamsAre p size := by
      cases size
      · have : moulin_core.params.FIPS_SMALL ⦃ _ => True ⦄ := by
          unfold moulin_core.params.FIPS_SMALL moulin_core.gauss.Gaussian.plus; step*
        exact (spec_imp_exists this).imp fun _ h => h.1
      · have : moulin_core.params.FIPS_LARGE ⦃ _ => True ⦄ := by
          unfold moulin_core.params.FIPS_LARGE moulin_core.gauss.Gaussian.plus; step*
        exact (spec_imp_exists this).imp fun _ h => h.1
    exact ⟨p, ⟨size.row.g₁, size.row.g₂, 0, 0, 181888, 3184000000, 0, 0, 0, 0, 0⟩, hp, size, hp, rfl, rfl, rfl, rfl⟩
  · have := cts_le hk
    rcases h with ⟨σ, _⟩ | _
    · obtain ⟨s, e⟩ := slice_of (l := (List.range (16384 * k.cts - 0)).map fun i => wordOf (σ (varAt k (0 + i))))
        (by rw [List.length_map, List.length_range]; omega)
      exact ⟨⟨s⟩, show Spans k s.val _ _ σ from e ▸ spanned 0 _ σ⟩
    · exact ⟨.new _, trivial⟩
  · have := cts_le hk; have := pairs_le hk
    have few := shown_few (k := k)
    rw [shownOf, List.length_map] at few
    obtain ⟨o, eo⟩ := slice_of (l := ((shownSlots k).map fun x => cells x.1 x.2).map wordOf)
      (by rw [List.length_map, List.length_map]; omega)
    have w : Words o.val ((shownSlots k).map fun x => cells x.1 x.2) := by
      simp only [eo, Words, nats, List.map_map]; exact List.map_congr_left fun _ _ => wordOf_val _
    rcases h with ⟨σ, _⟩ | _
    · obtain ⟨s, e⟩ := slice_of (l := (List.range (16384 * (k.cts + k.pairs.length) - 16384 * k.cts)).map
        fun i => wordOf (σ (varAt k (16384 * k.cts + i)))) (by rw [List.length_map, List.length_range]; omega)
      exact ⟨s, o, w, e ▸ spanned _ _ σ⟩
    · exact ⟨o, o, w, trivial⟩
  · letI X : Ext := @Ext.mk ⟨0, 0, 0, 0, 0⟩ (fun _ => fail .panic) (fun _ _ => fail .panic) fun _ _ => fail .panic
    refine ⟨X, fun toss l i hi => ?_⟩
    obtain ⟨a, b, e⟩ := stream_spec toss (i := i) (by omega)
    refine e ▸ spec_mono (g_yields a b) fun s hs => ⟨0, hs, ?_⟩
    have word (j) : Wire.word (Wire.bitsOf Moulin.P) 0 j = 0 := by
      simp only [Wire.word, Pi.zero_apply, Fin.val_zero, List.ofFn_const, Nat.ofDigits_replicate_zero, Nat.zero_mod]
    have kept : Wire.kept Moulin.P (2 * 5895 + 1024) 0 = List.replicate (2 * 5895 + 1024) 0 := by
      rw [Wire.kept, show Wire.word (Wire.bitsOf Moulin.P) 0 = fun _ => 0 from funext word, List.map_const', List.length_range,
        List.filter_replicate_of_pos (by decide)]
    rw [Wire.draw, kept, if_pos (by rw [List.length_replicate]; omega)]
    refine congrArg some (funext fun j => ?_)
    rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]; rfl
  · rw [show rounds k G r 1 g = _ from if_pos fun _ _ => ⟨IsSquare.one, one_ne_zero⟩]
    exact ends _ _ _ _
end Refine.MoulinUnaided.Prog
