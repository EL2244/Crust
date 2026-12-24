import Common.OracleGames.Proof.Chains
import Rime.Mldsa87.Proof.Stamped.Hide
import Rime.Mldsa87.Proof.Stamped.HideNone
import Rime.Mldsa87.Proof.Stamped.HideRun
import Rime.Proof.Oracle.Lifted.PadGamePTop
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Share
open Classical Function Shared.Games Common
open scoped ENNReal
namespace Veil
variable {ρ : Row} {W : World ρ.n}
def Early : Tie ρ W (Tab (Low.Ans (ρ := ρ) (W := W))) (Under₂ ρ W) := fun _ n S T u => Synced T u ∧ (∀ p, u.1.cells p = none) ∧
  u.1.next ≤ n ∧ ∀ w ∈ S, (∃ v, u.1.made w.a.n = some ⟨w.st, w.a.sd, v⟩) ∧ w.a' = { w.a with sd := 0 }
theorem val_ne {a b : Fin W.qC} (h : a ≠ b) : a.val ≠ b.val := fun e => h (Fin.ext e)
theorem fits_early : Fits (lowHost ρ W) (sealHost W false) early sealing Early where
  mono := fun _ _ _ _ _ _ _ i l s => ⟨i.1, i.2.1, i.2.2.1.trans l, fun w hw => i.2.2.2 w (s hw)⟩
  read x b n S T u := fun ⟨_, i⟩ => by
    have other (z : Low ρ W) (hz : ¬ isCm z) := (side_le (late := false) i.1 z hz).mono
      (J' := fun v T' v' u' => v' = v ∧ Early b.cells n S T' u') fun _ _ _ _ j => ⟨j.1, j.2.1, j.2.2 ▸ i.2⟩
    cases x with
    | commit gid j sd =>
      refine Le.peek (law_low (.s (.commit gid j sd))) ((law_ask ((gid, j), sd)).trans ?_) (fun _ => ⟨rfl, i⟩)
        fun v _ => ⟨rfl, i.1.cm ((gid, j), sd) v u.1, i.2⟩
      rw [i.2.1, i.1.1]; rfl
    | _ => exact other _ (by simp [isCm])
  f y b n S T u := fun ⟨_, i⟩ => (side_le i.1 (.f y) (by simp [isCm])).mono fun _ _ _ _ j => ⟨j.1, j.2.1, j.2.2 ▸ i.2⟩
  mask i q a lab v K n S T u j := by
    have := Le.over (h := lowHost ρ W) (h' := sealHost W false) (low := call) (low' := toSide) (I := Early K.book.cells n S)
      (fun z T u hz i => (side_le i.1 z (mk_not_cm hz)).mono fun _ _ _ _ j => ⟨j.1, j.2.1, j.2.2 ▸ i.2⟩)
      _ (inner_calls i q a lab v K) (inner_leaves i q a lab v K) T u j
    rwa [via_call] at this
  plan := ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  close st c n S T u i hn := fun F F' le => by
    show avg ((unif Seed).bind fun sd => lawWith _ ((call (Low.s (.commit st.1 st.2 sd))).bind _) T) F ≤ avg (lawWith _ (_ <$> toVault _) u) F'
    rw [lawWith_map, law_close st i.2.2.1 n.2, avg_map', avg_bind', avg_bind']
    refine avg_le_avg _ fun sd _ => ?_
    rw [lawWith_bind, law_low, avg_bind', avg_map', if_neg Bool.false_ne_true, i.1.1]
    have made (v : Dig × Dig) (o q b) : ∀ w ∈ insert (⟨st, ⟨n, o, q, b, sd, v.1, v.2⟩, ⟨n, o, q, b, 0, v.1, v.2⟩⟩ : Wait ρ W) S,
        (∃ v', update u.1.made n (some ⟨st, sd, v⟩) w.a.n = some ⟨w.st, w.a.sd, v'⟩) ∧ w.a' = { w.a with sd := 0 } := by
      rintro w (rfl | hw)
      · exact ⟨⟨v, update_self ..⟩, rfl⟩
      · rw [update_of_ne (val_ne (hn w hw).ne)]; exact i.2.2.2 w hw
    exact avg_peek (fun v => (avg_pure _ _).le.trans (le _ _ _ _ ⟨rfl, fun o q b => ⟨i.1, i.2.1, le_rfl, made v o q b⟩⟩))
      fun v => (avg_pure _ _).le.trans (le _ _ _ _ ⟨rfl, fun o q b => ⟨i.1.cm (st, sd) v _, i.2.1, le_rfl, made v o q b⟩⟩)
  shown w b c n S T u i hn hw := fun F F' le => by
    obtain ⟨⟨v, e⟩, e'⟩ := i.2.2.2 w hw
    show avg (PMF.pure ((w.a.sd, w.a.pad), T)) F ≤ avg (lawWith _ (_ <$> toVault (.send (.reveal w.a'.n))) u) F'
    rw [lawWith_map, e', law_reveal e, avg_map', avg_map', if_neg Bool.false_ne_true, avg_pure, avg_pure]
    refine le _ _ _ _ ⟨rfl, i.1, i.2.1, i.2.2.1, fun y hy => ?_⟩
    show (∃ v, update u.1.made w.a.n none y.a.n = _) ∧ _
    rw [update_of_ne (val_ne hy.2)]; exact i.2.2.2 y hy.1
def Late : Tie ρ W (Under₂ ρ W) (Tab (Low.Ans (ρ := ρ) (W := W))) := fun c n S u T => Synced T u ∧ u.1.cells = c ∧
  u.1.next ≤ n ∧ ∀ w ∈ S, (∃ sd, u.1.made w.a.n = some ⟨w.st, sd, (w.a.cm, w.a.pad)⟩) ∧ w.a' = w.a
theorem fits_late : Fits (sealHost W true) (lowHost ρ W) sealing late Late where
  mono := fun _ _ _ _ _ _ _ i l s => ⟨i.1, i.2.1, i.2.2.1.trans l, fun w hw => i.2.2.2 w (s hw)⟩
  read x b n S u T := fun ⟨bare, i⟩ => by
    have other (z : Low ρ W) (hz : ¬ isCm z) := (side_ge (late := true) i.1 z hz).mono
      (J' := fun v u' v' T' => v' = v ∧ Late b.cells n S u' T') fun _ _ _ _ j => ⟨j.1, j.2.1, j.2.2 ▸ i.2⟩
    cases x with
    | commit gid j sd =>
      have e := law_ask (late := true) (u := u) ((gid, j), sd)
      rw [i.2.1, i.1.1] at e
      show Le _ _ (toVault _) u ((b.cells ((gid, j), sd)).elim _ _) T _
      cases c : b.cells ((gid, j), sd) with
      | some v => rw [c] at e; exact Le.congr (Le.pure ⟨rfl, i⟩) e rfl
      | none =>
        rw [c] at e
        exact Le.peek e (law_low (.s (.commit gid j sd))) (fun _ => ⟨rfl, i⟩) fun v _ => ⟨rfl, i.1.cm ((gid, j), sd) v u.1, i.2⟩
    | stamp gid q cms total pads =>
      show Le _ _ _ u ((b.stamps _).elim _ _) T _
      rw [bare.2]; exact other _ (by simp [isCm])
    | _ => exact other _ (by simp [isCm])
  f y b n S T u := fun ⟨_, i⟩ => (side_ge i.1 (.f y) (by simp [isCm])).mono fun _ _ _ _ j => ⟨j.1, j.2.1, j.2.2 ▸ i.2⟩
  mask i q a lab v K n S u T j := by
    have := Le.over (h := sealHost W true) (h' := lowHost ρ W) (low := toSide) (low' := call) (I := Late K.book.cells n S)
      (fun z u T hz i => (side_ge i.1 z (mk_not_cm hz)).mono fun _ _ _ _ j => ⟨j.1, j.2.1, j.2.2 ▸ i.2⟩)
      _ (inner_calls i q a lab v K) (inner_leaves i q a lab v K) u T j
    rwa [via_call] at this
  plan := ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  close st c n S u T i hn := fun F F' le => by
    show avg (lawWith _ (_ <$> toVault _) u) F ≤ avg ((unif (Dig × Dig)).bind fun v => PMF.pure _) F'
    rw [lawWith_map, law_close st i.2.2.1 n.2, avg_map', avg_bind', avg_bind']
    refine avg_le fun sd => ?_
    rw [avg_map', if_pos rfl, peek, Option.elim, avg_map']
    refine avg_le_avg _ fun v _ => ?_
    rw [avg_pure]
    refine le _ _ _ _ ⟨rfl, fun o q b => ⟨i.1, i.2.1, le_rfl, ?_⟩⟩
    rintro w (rfl | hw)
    · exact ⟨⟨sd, by simp only [update_self, Option.getD_some]⟩, rfl⟩
    · show (∃ sd, update u.1.made n _ w.a.n = _) ∧ _
      rw [update_of_ne (val_ne (hn w hw).ne)]; exact i.2.2.2 w hw
  shown w b c n S u T i hn hw := fun F F' le => by
    obtain ⟨⟨sd₀, e⟩, e'⟩ := i.2.2.2 w hw
    show avg (lawWith _ (_ <$> toVault (.send (.reveal w.a.n))) u) F ≤ avg ((unif Seed).bind fun sd => PMF.pure ((sd, w.a'.pad), T)) F'
    rw [lawWith_map, e', law_reveal e, avg_map', avg_map', if_pos rfl, avg_bind']
    refine avg_le_avg _ fun sd _ => ?_
    rw [avg_pure]
    refine le _ _ _ _ ⟨rfl, i.1, ?_, i.2.2.1, fun y hy => ?_⟩
    · rw [← i.2.1]; rfl
    · show (∃ v, update u.1.made w.a.n none y.a.n = _) ∧ _
      rw [update_of_ne (val_ne hy.2)]; exact i.2.2.2 y hy.1
variable (C' : PieceSet (Gs ρ W))
theorem calls_side (c : SealCall ρ → Bool) {β : Type} (p : L ρ W β) (n : ℕ) : Law.Calls (onBelow c) (p.via toSide) n := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b
  | ask z k ih => exact ⟨Nat.zero_le _, ih⟩
theorem sealing_few (c : SealCall ρ → Bool) : (sealing (ρ := ρ) (W := W)).Few (onBelow c) where
  h b x := by cases x <;> exact Law.calls_mono (calls_one _) (by omega)
  f b y := Law.calls_mono (calls_one _) (by omega)
  close st n := Law.calls_map.2 (calls_one _)
  plan _ _ _ _ _ := trivial
  shown st a b := Law.calls_map.2 (calls_one _)
  mask i S a lab v K := calls_side _ _ _
theorem seal_profile : (toSeal C').Profile isOra (· matches .ask _) (max · 1) := by
  rintro (x | y | _ | _ | _ | _ | _) s o <;> try cases o
  · refine ⟨sealing.h s.kept.book x, rfl, fun k => ?_⟩
    cases x <;> first | exact ⟨le_max_right .., fun _ => trivial⟩ | exact ⟨rfl, le_max_left .., fun _ => trivial⟩
  · exact ⟨sealing.f s.kept.book y, rfl, fun k => ⟨le_max_right .., fun _ => trivial⟩⟩
theorem no_look {Q₀ β : Type} {R₀ : Q₀ → Type} {c : Q₀ → Bool} {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
    {p : Prog (Q₀ ⊕ Z) (Two R₀ V) β} (h : Law.Calls (onBelow c) p 0) (T) : Law.Calls c (p.serve (keeps ν) T) 0 := by
  induction p generalizing T with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (h b hb) T
  | ask x k ih =>
    rcases x with x | z
    · exact ⟨h.1, fun r => Law.calls_mono (ih r (Law.calls_mono (h.2 r) (Nat.sub_le ..)) T) (Nat.zero_le _)⟩
    · show Law.Calls c ((keeps ν (.inr z) T).bind _) 0
      simp only [keeps]
      split
      · exact ih _ (h.2 _) T
      · exact fun v _ => ih v (h.2 v) _
theorem sealing_none : Mute (sealing (ρ := ρ) (W := W)) (onBelow (· matches .look _)) where
  h b x := by cases x <;> exact ⟨le_rfl, fun _ => trivial⟩
  f b y := ⟨le_rfl, fun _ => trivial⟩
  close st n := ⟨le_rfl, fun _ => trivial⟩
  plan _ _ _ _ _ := trivial
  shown st a b := ⟨le_rfl, fun _ => trivial⟩
  mask i S a lab v K := calls_side _ _ _
theorem card_seed : (Fintype.card Seed : ℝ) = 2 ^ 384 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show 256 = 2 ^ 8 from rfl, ← pow_mul, Nat.cast_pow]; rfl
end Veil
open Rime.Mldsa87.Share.Veil in
theorem seals (T : Tools) : Seals := by
  intro ρ W C' B _ v N hv hN μ
  have own : (toSeal C').Own isOra (onBelow (· matches .ask _)) B (mine ρ N) :=
    (T.owns _ _ _ _ _ _ _ _ (toSeal C') isOra _ B N hN).1 _ _ (steps_of _ (fun _ => calls_begin)
      (calls_answer (sealing_few _) C') (calls_final (sealing_few _) false))
  have pass := (T.passes _ _ _ _ _ _ _ _ (toSeal C') isOra _ _ (seal_profile C')).1 ⟨⟨⟨0, 0, 0, none, none, fun _ => none, false, none,
    fun _ => ⟨none, none⟩, []⟩, fun _ => ⟨none, none⟩, .empty⟩⟩ B v _ own hv
  have look : Law.Calls (· matches .look _) ((toSeal C').run B ()) 0 := Law.calls_map.2 (no_look _ (none_play sealing_none C' false B) _)
  have res := T.hides _ _ _ _ ((toSeal C').run B) (v.under (max · 1) (mine ρ N)) 0 μ (by positivity)
    (by refine cast (congrArg (Gains.Bounds _ · _) ?_) pass; funext x; cases x <;> rfl)
    (calls_sub (fun x h => by cases x <;> first | rfl | cases h) look)
  obtain ⟨Z, V, C, out, ok, hid, e1, e2⟩ := PadGame.carry (Stem ρ) Seed (Cell ρ) (fun _ => unif _) W.qC ((toSeal C').run B ())
  rw [card_seed] at hid e1
  have near := res Z V C out ok hid
  simp only [Gains.under, max_self, one_mul, zero_add] at near
  refine ⟨_, ENNReal.toReal_nonneg, le_trans ?_ (e1.trans (le_of_eq ?_)), chains.2.2.1 _ _ _ _ _ _ _ (add_le_add_left (e2.trans ?_) _) le_rfl near⟩
  · rw [stored, chance_lazy T, seal_chance]
    refine ENNReal.toReal_mono (avg_ne_top _ fun _ => by split <;> simp) ?_
    have := Fits.play C' fits_early (t := fun _ => none) (t' := (.empty, fun _ => none, fun _ => none))
      ⟨⟨fun _ => rfl, fun _ _ => rfl⟩, fun _ => rfl, le_rfl, fun _ h => h.elim⟩ false B
    refine this (fun r => indB r.1) _ fun a _ a' _ e => ?_
    subst e; cases a' <;> simp [indB]
  · rw [show (2 : ℝ) * 2 ^ 384 = 2 ^ 385 from (pow_succ' 2 384).symm]; rfl
  · rw [stored, chance_lazy T, seal_chance]
    refine ENNReal.toReal_mono (avg_ne_top _ fun _ => Share.Veil.ind_le_one _) ?_
    have := Fits.play C' fits_late (t' := fun _ => none) (t := (.empty, fun _ => none, fun _ => none))
      ⟨⟨fun _ => rfl, fun _ _ => rfl⟩, rfl, le_rfl, fun _ h => h.elim⟩ false B
    refine this _ (fun r => indB r.1) fun a _ a' _ e => ?_
    subst e; cases a' <;> simp [indB]
end Rime.Mldsa87.Share
