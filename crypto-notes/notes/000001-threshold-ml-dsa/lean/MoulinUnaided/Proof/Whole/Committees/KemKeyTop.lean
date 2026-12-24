import Common.Hops.Proof.ToolsHold
import MoulinUnaided.Proof.Whole.Committees.KemKeySigned
import MoulinUnaided.Proof.Whole.Committees.KemKeyUpon
import MoulinUnaided.Proof.Whole.Kem.FreezeMove
import MoulinUnaided.Proof.Whole.Kem.MeanKem
open Common Common.Hop MoulinUnaided.Whole.Pairwise.KemCode
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts.KemCode
open Classical Finset
open scoped ENNReal
open Common (NoDraw avg laws)
open Common (Layer Game odds)
open Common.Hop (val)
open Common.Hop (eval via_bind via_map)
open MoulinUnaided.Whole.Pairwise.KemCode (Mid fixLow fixMid Frozen FrozenGame Moved Pins tabled call_via via_via serve_stay sided aside_via via_then via_draw via_eval noDraw_bind noDraw_all eval_all read_via run_at across across_of across_le body body_via play_via odds_across chance_across outward onward answered moved_across fail_across clash_across)
variable {G : Moulin.Engine.Setup} {T : Kinds} {I Q₀ α : Type} {R₀ : Q₀ → Type} {N : Hosts G} {B : Net G T I R₀}
variable {K : Kem} {Λ : Layer I R₀ α (Public N) Ans Bool} {nb : ℕ} {f : Public N → Prf G T} {S : Sight B Λ.σ}
  (A : I × Public N → Prog (Up B N ⊕ Site) (Common.Two (Up.Reply B N) Val) α)
theorem fixes_onward (t : KemCode.Table) : Fixes (N := N) (T := T) (R' := Asked) (R'' := fun _ : Bytes => Option Block) Λ t (onward t) :=
  fixes_mid Λ t
section
variable (mv : KemCode.Moved) (fr : Frozen) (hK : K.Plain)
include mv fr hK
theorem kem_across (hB : K.Blank) (s : Slot N) (real : Bool) : (K.game real).chance ((toKem K Λ nb f S s).run A) = across fun t =>
    side (K.at t) real ((OnHosts.toKem (K.at t) nb f (fixedAt Λ t) S s).run fun i => (A i).via (sifted t)) := by
  obtain ⟨p, e, e'⟩ : ∃ p : _ → Cells Λ T Asked Bool, (∀ c, body (toKem K Λ nb f S s) A c = (p c).via outward) ∧ ∀ t c,
      (p c).via (onward t) = body (OnHosts.toKem (K.at t) nb f (fixedAt Λ t) S s) (fun i => (A i).via (sifted t)) c := by
    refine ⟨body (upon K Λ nb f S 1 _ _) A, fun c => Eq.trans (Eq.symm ((Hop.via_bind ..).trans (congrArg _ (funext fun y =>
      (Hop.via_bind ..).trans (congrArg (· >>= _) (Hop.via_serve ..)))))) (congrArg (Prog.via · _) (funext ?_)),
      fun t c => (fixes_onward t).upon nb f S A hK hB c (via_draw _ fun w =>
        via_then ((run_at (fixes_onward t).pins (noDraw_made hK ..)).trans (congrArg pure (eval_made ..))) _) fun k y => ?_⟩
    · rintro (_ | (_ | _) | _) <;> rfl
    · cases y
      · exact (apply_ite (Prog.via _) ..).trans (if_congr Iff.rfl rfl (run_at (fixes_onward t).pins (hK.2.2 ..)))
      all_goals rfl
  refine (chance_on ..).trans (Eq.trans (congrArg chance (congrArg (Prog.bind _) (funext fun y => ?_)))
    ((moved_across (W := Ora.Reply (N := N) (T := T)) mv fr Λ.ν (fun _ => unif _) (unif (Wide × Block × Block))
      (c := fun w => K.gen w.1 >>= fun k => K.enc k.1 w.2.1 >>= fun c => pure ((k.1, c.1, if real then c.2 else w.2.2), k.2, c.1))
      (fun _ => ?_)
      (fun y x => if x = y.2.2 then pure none else some <$> run call (K.dec y.2.1 x))
      (fun t y x => if x = y.2.2 then none else some ((K.at t).dec y.2.1 x)) (fun t y x h pins => ?_) fun y => p y.1).trans
      (congrArg across (funext fun t => ?_))))
  · refine (congrArg (· >>= _) (serve_stay (g := answered _) (by rintro (_ | _) <;> rfl) _)).trans ?_
    rw [bind_map_left, ← e]
    exact bind_pure _
  · exact KemCode.noDraw_bind (hK.1 _) fun _ => KemCode.noDraw_bind (hK.2.1 ..) fun _ => trivial
  · split_ifs
    · rfl
    · exact (Hop.via_map ..).trans (congrArg _ (run_at (t := t) (fun z v e => (call_via ..).trans (pins z v e)) (hK.2.2 ..)))
  · simp only [e', eval_bind, eval_pure]
    rfl
end
theorem given_across (fg : FrozenGame) (hK : K.Plain) (X : I × Drawn N → Prog (Q₀ ⊕ Site) (Common.Two R₀ Val) α) :
    (given K Λ).chance X = across fun t => (OnHosts.given N (K.at t) (fixedAt Λ t)).chance fun i => (X i).via (tabled t) := by
  refine (chance_on ..).trans ((across_of (fg ..) fun _ => PMF.coe_le_one ..).trans (congrArg across (funext fun t =>
    Eq.trans (congrArg (fun p => (Common.lazy _ p (fun _ => none) true).toReal) ?_) (tools.plays.2 _ _ _ _ (OnHosts.given N (K.at t) (fixedAt Λ t)) _).symm)))
  have e {β : Type} (p : KemCode.Low Λ.V β) {g} (h : ∀ z, fixLow t.part z = g z) :
      p.via (fixLow t.part) = raise (lower (p.via g)) :=
    by rw [raise_lower, funext h]
  have pins : Pins t fun z => (call (Sum.inl z) : KemCode.Low Λ.V _).via (fixLow t.part) :=
    fun z v e => (call_via ..).trans (by rw [fixLow, e]; rfl)
  refine play_via _ _ ?_ ?_ fun _ _ => e _ fun | .inl _ => rfl | .inr _ => rfl
  · refine (Hop.via_bind ..).trans ((congrArg (· >>= _) (hosts_at hK fun s => (read_via ..).trans (pins.read s))).trans ?_)
    refine congrArg (Prog.draw _) (funext fun w => (Hop.via_bind ..).trans (Eq.trans ?_ (raise_bind ((fixedAt Λ t).first (Drawn.of (K.at t) w.1 w.2).pk) _).symm))
    exact congrArg (· >>= _) (e _ fun | .inl _ => rfl | .inr _ => rfl)
  rintro (x | z) s
  · refine Eq.trans ?_ (bind_pure (raise ((fixedAt Λ t).host x s))).symm
    exact e (Λ.host x s) fun | .inl _ => rfl | .inr _ => rfl
  · exact (Hop.via_map ..).trans (congrArg ((·, s) <$> ·) ((read_via ..).trans (pins.read z)))
theorem plain_at (hK : K.Plain) (hB : K.Blank) (t : KemCode.Table) (i) : ((plain K nb f B).run A i).via (tabled t) =
    (OnHosts.plain N (K.at t) nb f B).run (fun i => (A i).via (sifted t)) i := by
  refine (aside_via ..).trans (congrArg _ (body_via (sifted t) (sided (tabled t))
    rfl ?_ fun _ _ => rfl))
  rintro (x | z) s
  swap
  · rfl
  have code {β : Type} {p : Code β} (hp : NoDraw p) : (p.via fun z => call (Sum.inl (Sum.inr z)) :
      Prog ((Q₀ ⊕ Site) ⊕ Ora N T) (Common.Two (Common.Two R₀ Val) Ora.Reply) β).via (sided (tabled t)) = pure (eval t.at p) :=
    (KemCode.via_via ..).trans (via_eval _ hp fun _ => rfl)
  by_cases fit : Fits x
  swap
  · rw [show sifted t (.inl x) = pure (refused x) from if_neg fit]
    exact congrArg (Prog.via _) (if_pos fit)
  rw [show sifted t (.inl x) = call x from if_pos fit]
  refine (congrArg (Prog.via _) (if_neg (not_not.2 fit))).trans ?_
  refine (Hop.via_bind ..).trans ((congrArg (· >>= _) (code (noDraw_met hK x))).trans (Eq.trans ?_ (bind_pure _).symm))
  refine Eq.trans ?_ (congrFun₂ (plain_host (α := α) (K.at t) nb f) x s).symm
  refine (Hop.via_map ..).trans (congrArg _ ((Hop.via_serve ..).trans (congrArg₂ (fun h q => (ofCoins q).serve h s.2.2)
    (funext₂ fun y w => ?_) (layer_met hB ..))))
  cases y with
  | aim | go => exact (Hop.via_map ..).trans (congrArg _ (KemCode.via_via ..))
  | svc y =>
    refine (Hop.via_map ..).trans (congrArg _ ((KemCode.via_via ..).trans (congrArg (Prog.via · _) (funext fun y => ?_))))
    cases y
    · exact code (hK.2.2 ..)
    all_goals rfl
  | _ => rfl
theorem linked : Linked := by
  intro G T I Q₀ α R₀ N Λ B S K nb f A hK hB hL
  have fr := frozen; have mv := KemCode.moved
  unfold links KemCode.Kem.cca prf
  rw [keyed_across A fr hK hB, fail_across mv fr hK, clash_across mv fr hK, given_across frozenGame hK]
  simp only [kem_across A mv fr hK hB, table_across A fr hK hB, pair_across A fr hK hB]
  refine across_le fun t => ?_
  rw [funext (plain_at A hK hB t)]
  exact signed (K.at t) nb f (Λ := fixedAt Λ t) S _ (hL t.part fun _ => rfl)
end MoulinUnaided.Whole.Pairwise.OnHosts.KemCode
