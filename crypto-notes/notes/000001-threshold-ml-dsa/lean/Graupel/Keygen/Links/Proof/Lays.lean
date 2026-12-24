import Graupel.Keygen.Links.Proof.LaysInv
/-! # The real store is the layer over the real parts

Each fair call gives equal answers on both sides and keeps the relation. -/
noncomputable section
namespace Graupel.Keygen.Links.Laying
open Classical Finset Function Common Common.Threshold Whole
open MoulinUnaided (Bits shareBits)
open MoulinUnaided.EngineWire (value value_some_r value_none_r)
open Common.Channels (win Cp win_ret win_draw win_ask win_le_one)
open scoped ENNReal
variable {Λ : Tools} (N : ℕ) {C : Finset Party} {S : Set (Party × ℕ)} {w : Ring Λ} {T : Big Λ} {l : Lay Λ} {o : Answers}
  {t : Λ.Paired Λ.Name Λ.Hist → Option Key} {a : PadTable Λ} {m : ℕ → Party → Option Padded} {g : Hashes}
  {u : Party → Option (Digest × Vow × Option Bits × Option Digest)} {b : Hashes}
  {c : Tab (Tools.Secret.Ans Λ (S := Λ.Name) (D := Λ.Hist))} (I : Inv C S w T l (o, t, (a, m), (g, u), b, c))

/-- Equal answers, and the relation on the new states. -/
abbrev Out (C : Finset Party) (S : Set (Party × ℕ)) {α : Type} (r : (α × Ring Λ) × Big Λ) (r' : (α × Lay Λ) × Reals Λ) : Prop :=
  r.1.1 = r'.1.1 ∧ Inv C S r.1.2 r.2 r'.1.2 r'.2
theorem still {α β : Type} {p : Base Λ α} {p' : Pieces Λ α} {s}
    (k : Cp (Level C S w l) (lawWith (ro laws) p T) (lawWith (reals N C) p' s)) (f : α → β) :
    Cp (Out C S) (lawWith (ro laws) ((f ·, w) <$> p) T) (lawWith (reals N C) ((f ·, l) <$> p') s) :=
  Cp.fmap k _ _ fun _ _ e => ⟨congrArg f e.1, e.2⟩
theorem unif_opening : (unif Coins).map (·.2.2.1) = unif Digest := by
  have : (unif Coins).map (·.2.2.1) = (((unif Coins).map Prod.snd).map Prod.snd).map Prod.fst := by
    rw [PMF.map_comp, PMF.map_comp]; rfl
  rw [this, unif_snd, unif_snd, unif_fst]
/-- The rounds that are used after a call. -/
def next (S : Set (Party × ℕ)) : Prim Λ → Set (Party × ℕ) | .pad i ι .. => insert (i, ι) S | _ => S
include I
theorem vow_cp {i} (h x) (hi : i ∈ honest N C) : Cp (Out C S) (lawWith (ro laws) (Ring.answer N C (.vow i h x) w) T)
    (lawWith (reals N C) (Lay.answer N C false (.inr (.vow i h x)) l) (o, t, (a, m), (g, u), b, c)) := by
  rw [Ring.answer, Lay.answer]
  rcases I.vowed i with ⟨h1, h2, h3⟩ | ⟨k, r, z, s, y, h1, h2, h3⟩
  swap
  · rw [h1, h2, if_pos (by simp)]
    refine (map_vowing _ _ _ _ _ _ _ _ _ _ _ (.vow ..) (·, l)).symm ▸ ?_
    simp only [Vows.host, show u i = _ from h3, PMF.pure_map]
    exact Coupled.pure ⟨rfl, I⟩
  have hm : m 31 i = none := by_contra fun e => by simpa [h1] using I.sent 31 i e
  simp only [h1, h2, Option.isSome_none, Bool.false_eq_true, if_false, bind_map_left]
  refine (fix_cp N I h x hi hm).seq ?_
  rintro ⟨y₀, T₀⟩ ⟨_, _⟩ ⟨y, a', e, J, rfl⟩
  dsimp only at e J ⊢
  rw [lawWith_seq (reals N C), law_padding, Named.real, PMF.pure_map, PMF.pure_bind, e]
  dsimp only
  rw [show (update m 31 (update (m 31) i (some y)) 31 i).getD 0 = y by simp]
  generalize shareBits _ = x'
  refine (map_vowing _ _ _ _ _ _ _ _ _ _ _ (.vow ..) _).symm ▸ ?_
  simp only [Vows.host, show u i = _ from h3, PMF.map_bind, PMF.map_comp]
  rw [lawWith_seq, show lawWith (ro laws) (Ring.coins (.opening h.1 i h x')) T₀ = _ from lawWith_call ..,
    ro_none _ (J.unread _ _ _ _ h1), ← unif_opening, PMF.bind_map, PMF.bind_map]
  refine Cp.same (unif Coins) fun v => ?_
  have f : Off (kind C) 6 T₀ (update T₀ (.inr (.inr (.opening h.1 i h x'))) (some v)) :=
    fun z hz => update_of_ne (by rintro rfl; exact hz rfl) ..
  rw [comp_apply, comp_apply, lawWith_seq, show lawWith (ro laws) (Ring.hash _) _ = _ from lawWith_call .., PMF.map]
  refine (hash_cp (J.com.off f) _ (if_neg (mem_filter.1 hi).2.2)).bind ?_
  rintro ⟨r, T₁⟩ ⟨_, g'⟩ ⟨rfl, k⟩
  exact Coupled.pure ⟨rfl, J.committed (s := Λ.sid h.1) (x := some x') f (fun s j h x ne => update_of_ne (by simp [ne]) ..) k.1 k.2
    (by simp) fun j ne => by simp [ne]⟩
theorem prim_cp (x : Prim Λ) (hx : x.Fair Λ N C) (hS : ∀ i ι h y, x = .pad i ι h y → (i, ι) ∉ S) : Cp (Out C (next S x))
    (lawWith (ro laws) (Ring.answer N C x w) T) (lawWith (reals N C) (Lay.answer N C false (.inr x) l) (o, t, (a, m), (g, u), b, c)) := by
  cases x with
  | link i names keys =>
    exact Coupled.pure ⟨rfl, { I with names := congrArg (update · i names) I.names, keys := congrArg (update · i keys) I.keys }⟩
  | pad i ι h x =>
    have hm : m ι i = none := by_contra fun e => hS i ι h x rfl (by simpa [hx.2] using I.sent ι i e)
    rw [Ring.answer, Lay.answer, map_eq_pure_bind]
    refine (fix_cp N I h x hx.1 hm).seq ?_
    rintro ⟨y₀, T₀⟩ ⟨_, _⟩ ⟨y, a', e, J, rfl⟩
    rw [lawWith_map, law_padding, Named.real, PMF.pure_map, PMF.pure_map]
    exact Coupled.pure ⟨by simpa only [update_self, Option.getD_some] using e, J.padded hx.2 y⟩
  | tag i j e h =>
    simp only [Ring.answer, Lay.answer, Ring.stream, Lay.known, Lay.at', I.keys]
    rw [I.names]
    split_ifs
    · exact Coupled.pure ⟨rfl, I⟩
    refine (map_tagging _ _ _ _ _ _ _ _ _ _ _ (.make _) (·, l)).symm ▸ ?_
    rw [lawWith_map, show lawWith (ro laws) (.ask _ .ret) T = _ from lawWith_call ..]
    exact Coupled.map ((tag_cp I.tags _ _ _ _ _).imp fun r r' k => ⟨k.1.symm, I.setTags k.2.1 k.2.2⟩)
  | test i j e h y =>
    simp only [Ring.answer, Lay.answer, Ring.stream, Lay.known, Lay.at', I.keys]
    rw [I.names]
    split_ifs
    · cases e
      case vow k =>
        refine ((congrArg (lawWith _ · _) (Functor.map_map ..)).trans (map_printing _ _ _ _ _ _ _ _ _ _ _ (.peek _) _)).symm ▸ ?_
        rw [Prints.real, PMF.pure_map]
        exact Coupled.pure ⟨rfl, I⟩
      all_goals exact Coupled.pure ⟨rfl, I⟩
    refine (map_tagging _ _ _ _ _ _ _ _ _ _ _ (.test _ _) (·, l)).symm ▸ ?_
    rw [MoulinUnaided.EngineWire.Tags.host, if_pos rfl, PMF.map_comp, lawWith_map, show lawWith (ro laws) (.ask _ .ret) T = _ from lawWith_call ..]
    exact Coupled.map ((tag_cp I.tags _ _ _ _ _).imp fun r r' k => ⟨congrArg (· = y) k.1.symm, I.setTags k.2.1 k.2.2⟩)
  | point i j sends h =>
    cases sends
    exacts [still N (stream_cp N I i j _ _ rfl) (·.2.1), still N (stream_cp N I i j _ _ rfl) (·.2.1)]
  | encrypt i j h x => exact still N (stream_cp N I i j _ _ rfl) (x + ·.2.1)
  | decrypt i j h x => exact still N (stream_cp N I i j _ _ rfl) (x - ·.2.1)
  | stored i j s => exact still N (stream_cp N I i j _ _ rfl) (·.2.2)
  | masks i s => exact still N (reading_cp N I ⟨.inr (.masks s i), _⟩ rfl) (·.1)
  | errors i h => exact still N (reading_cp N I ⟨.inr (.errors h.1 i h), _⟩ rfl) (·.2.1)
  | coinKey i h x => exact still N (reading_cp N I ⟨.inr (.coinKey i h x), _⟩ rfl) (·.2.2.2)
  | vow i h x => exact vow_cp N I h x hx
  | reveal i =>
    rw [Ring.answer, Lay.answer]
    rcases I.vowed i with ⟨h1, h2, -⟩ | ⟨k, r, z, s, y, h1, h2, h3⟩ <;> simp only [h1, h2]
    · exact Coupled.pure ⟨rfl, I⟩
    rw [lawWith_seq, law_padding, Named.real, PMF.pure_map, PMF.pure_bind]
    refine (map_vowing _ _ _ _ _ _ _ _ _ _ _ (.reveal ..) (·, l)).symm ▸ ?_
    simp only [Vows.host, show u i = _ from h3, PMF.pure_map]
    exact Coupled.pure ⟨rfl, I⟩
  | G x => exact still N (hashing_cp N I x) id
omit I
theorem run_le (Z : Steps Λ Prop) {S s s'} (hZ : Fresh Λ N C Z S) (I : Inv C S s.1 s.2 s'.1 s'.2) :
    win (store Λ N C) Z s ≤ win (under (reals N C) (Lay.answer N C false)) Z s' := by
  induction Z generalizing S s s' with
  | ret y => rw [win_ret, win_ret]
  | draw p k ih => rw [win_draw, win_draw]; exact mean_mono p fun y hy => ih y (hZ y hy) I
  | ask x k ih =>
    obtain ⟨w, T⟩ := s
    obtain ⟨l, o, t, ⟨a, m⟩, ⟨g, u⟩, b, c⟩ := s'
    have key (S') (hk : ∀ r, Fresh Λ N C (k r) S') (cp : Cp (Out C S') (lawWith (ro laws) (below Λ N C x w) T)
        (lawWith (reals N C) (Lay.answer N C false x l) (o, t, (a, m), (g, u), b, c))) :
        win (store Λ N C) (.ask x k) (w, T) ≤ win (under (reals N C) (Lay.answer N C false)) (.ask x k) (l, o, t, (a, m), (g, u), b, c) := by
      rw [win_ask, win_ask, store, under, under, mean_map, mean_map]
      refine (cp _ _ (fun _ => win_le_one ..) fun r r' e => ?_).trans_eq (by rw [one_mul, add_zero])
      rw [← e.1]; exact ih _ (hk _) e.2
    rcases x with z | x
    · refine key S hZ ?_
      rw [law_oracle, show lawWith (ro laws) (below Λ N C (.inl z) w) T = (ro laws (.inl (.inl z)) T).map fun r => ((r.1, w), r.2)
        from rfl]
      exact Coupled.map ((oracle_cp I.oracles z).imp fun r r' e => ⟨e.1.symm, I.setOracles e.2.1 e.2.2⟩)
    · refine key (next S x) ?_ (prim_cp N I x ?_ ?_)
      · cases x <;> first | exact hZ.2 | exact hZ.2.2
      · cases x <;> exact hZ.1
      · rintro i ι h y rfl; exact hZ.2.1
theorem _root_.Graupel.Keygen.Links.lays : Lays := fun Λ N C Z hZ => by
  rw [realParts, worth_laid _ _ _ _ _ _ _ _ N C false (fun _ => False) fun _ => rfl]
  simp only [not_false_eq_true, and_true]
  exact run_le N Z hZ ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ _ _ => rfl, fun _ _ h => absurd rfl h, fun _ => .inl ⟨rfl, rfl, rfl⟩⟩
end Graupel.Keygen.Links.Laying
