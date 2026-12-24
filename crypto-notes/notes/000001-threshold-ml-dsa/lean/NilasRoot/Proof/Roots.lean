import NilasRoot.Statement.Roots
import NilasRoot.Proof.Root
import NilasRoot.Proof.Count
import Common.Threshold.Proof.Hierarchy
/-! # Proofs on roots and on the format -/
noncomputable section
namespace NilasRoot
open Classical Function Common Common.Ladder Common.Threshold

theorem serve_route {Q Q' Q'' α σ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} (f : (x : Q) → Prog Q' R' (R x))
    (h : (y : Q') → σ → Prog Q'' R'' (R' y × σ)) (p : Prog Q R α) (s : σ) :
    (p.via f).serve h s = p.serve (fun x s => (f x).serve h s) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih => exact (serve_bind h (f x) _ s).trans (congrArg _ (funext fun r => ih r.1 r.2))
theorem leaves_ite {Q α : Type} {R : Q → Type} {P : α → Prop} {c : Prop} [Decidable c] {p q : Prog Q R α} (hp : Leaves P p)
    (hq : Leaves P q) : Leaves P (if c then p else q) := by split_ifs <;> assumption
theorem line_key {O : Oracles} {τ : Types} {S : Scheme τ O.Z O.V} {M : Model S} {w b h₀ h} (l : M.Line w b h₀ h) :
    h.key = h₀.key := by
  induction l with
  | first => rfl
  | next _ _ _ _ ih => exact ih
/-- Only requests for the holding and the message count. -/
theorem trivial_for {O : Oracles} {τ : Types} {S : Scheme τ O.Z O.V} {M : Model S} {w : Log S} {d d' : τ.Card → Request τ → Prop}
    {h m l} (hd : ∀ c r, r.share = h → r.msg = m → d c r → d' c r) (t : M.Trivial w d false h m l) : M.Trivial w d' false h m l := by
  fin_cases l
  · obtain ⟨r, hr, c, hc, e⟩ := t; exact ⟨r, hr, c, hc, hd c r hr.1 hr.2 e⟩
  · exact Model.Enough.mono M w (fun c ⟨r, hr, e⟩ => ⟨r, hr, hd c r hr.1 hr.2 e⟩) t
  · obtain ⟨r, hr, e⟩ := t; exact ⟨r, hr, e.mono M w fun c => hd c r hr.1 hr.2⟩
  · obtain ⟨r, hr, e, a, b⟩ := t
    exact ⟨r, hr, e.mono M w fun c => hd c r hr.1 hr.2, fun c hc hh he => hd c r hr.1 hr.2 (a c hc hh he), b⟩
  · obtain ⟨r, hr, e, a, b⟩ := t
    exact ⟨r, hr, e.mono M w fun c => hd c r hr.1 hr.2, fun c hc hh => hd c r hr.1 hr.2 (a c hc hh), b⟩
theorem thresholdRoot : ThresholdRoot := by
  intro O τ S M C enc level
  refine ⟨fun B => ⟨?_, fun q h i => ?_⟩, fun hT f g l p e => ?_⟩
  · let T := Root.threshold M C enc level
    let Inv (s : Config S × List T.Q) : Prop :=
      ∀ i run r, s.1.log.Started i run (.sign r) → ⟨.step i run (.inl (.sign r)), nofun⟩ ∈ s.2
    have step (x s) (n : Inv s) : Leaves (fun r => Inv r.2) (T.logged.answer x s) := by
      rcases x with z | ⟨z | ⟨i, run, x⟩ | i | ⟨c, x⟩, hx⟩
      · exact fun _ => n
      · exact absurd rfl hx
      · refine leaves_map (leaves_ite ?_ ?_)
        · refine leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) ?_
          rintro ⟨⟨y, t⟩, z⟩ -
          intro j run' r ⟨o, l, e⟩
          rcases List.mem_cons.1 e with e | e
          · cases e; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (n j run' r ⟨o, l, e⟩)
        · exact n
      · show Inv (_, s.2)
        split_ifs
        · exact fun j run r ⟨o, l, e⟩ => n j run r ⟨o, l, (List.mem_cons.1 e).resolve_left nofun⟩
        · exact n
      · exact leaves_map (leaves_ite (leaves_all _ fun _ => n) n)
    rw [Root.forge, Challenger.adv, Model.adv, Model.game, Model.play, pr_lazy, pr_lazy]
    refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (win_le_one ..)) ?_
    show win _ ((_ <$> _ <$> S.setup) >>= _) _ ≤ _
    rw [bind_map_left, bind_map_left, bind_assoc]
    refine win_bind_mono _ _ _ ?_
    rintro ⟨⟨pub, state, shared⟩, U⟩ -
    show _ ≤ win _ ((_ <$> Prog.via _ _).serve M.answer _ >>= _) _
    rw [serve_map, serve_route, bind_map_left, serve_image (h := T.logged.answer) Prod.fst _ _ (_, []), bind_map_left]
    swap
    · rintro (z | x) s
      · rfl
      · exact (Ladder.bind_ret _).trans ((id_map _).symm.trans (Functor.map_map (x := M.answer x.1 s.1)
          (fun y => (y.1, y.2, if T.took x y.1 then x :: s.2 else s.2)) fun r => (r.1, r.2.1)).symm)
    refine win_bind_mono _ _ _ fun r hr => ?_
    have n : Inv r.1.2 := serve_keeps _ _ (fun k _ => Inv k) (fun x k U n => leaves_support (step x k n) _ U) _ _ _
      (fun i run r ⟨o, l, e⟩ => by simp at e) r hr
    show win _ ((M.valid _ _ _ >>= _) >>= _) _ ≤ win _ (M.valid _ _ _ >>= _) _
    rw [bind_assoc]
    refine win_bind_mono _ _ _ fun v _ => win_le_pure _ (p := pure _) ?_ _ _
    rintro ⟨⟨a, k, e⟩, b⟩
    refine ⟨a, fun h l t => not_not.1 b h l (trivial_for (fun c q hh hm ⟨i, hi, run, st⟩ => ⟨i, hi, run, ?_⟩) t)⟩
    exact List.mem_filter.2 ⟨n i run q st, decide_eq_true (by rw [← e, ← hm, ← k, ← line_key l, ← hh])⟩
  · refine Ends.calls (all := false) (P := fun _ => True) (((ends_of_calls (h i)).via ?_).map fun _ h => h)
    rintro (z | x)
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact ⟨by simp [x.2], fun _ => trivial⟩
  · obtain ⟨h, e⟩ := not_forall.1 e
    obtain ⟨l', t⟩ := Classical.not_imp.1 e
    obtain ⟨r, ⟨hh, hm⟩, c, hc, a⟩ := Model.Trivial.down M g.log hT (p.2 h (Model.Line.reach M g.log l')) (Fin.zero_le level)
      nofun (not_not.1 t)
    exact ⟨r, c, hh ▸ l', hm, hh ▸ hc, a⟩

theorem singleRoot : SingleRoot := by
  intro O Γ B
  rw [Root.forge, Challenger.adv, SigScheme.euf]
  show Env.Pr _ ((_ <$> _ <$> Γ.keygen) >>= _) = _
  rw [bind_map_left, bind_map_left]
  refine congrArg _ (congrArg _ (funext fun k => ?_))
  refine (congrArg (· >>= _) (serve_image (fun l : List (Bytes × Option Γ.Sig) => (k, l.map Prod.fst))
    (h := Γ.oracle k.2) (H := (Root.single Γ).logged.answer) ?_ (B k.1) [])).trans ((bind_map_left ..).trans ?_)
  swap
  · rw [serve_map, bind_map_left]
    exact congrArg _ (funext fun r => congrArg _ (funext fun v => congrArg pure (by simp [Root.asked, List.filter_eq_nil_iff])))
  rintro (z | m) l
  · rfl
  · show _ <$> _ <$> Γ.sign k.2 m = _ <$> _ <$> Γ.sign k.2 m
    simp only [Functor.map_map]; rfl

theorem plainFormat : PlainFormat := fun S Z₀ Z₁ root leaf holds ctx enc inj n => by
  refine ⟨fun x f m (e : m = _) => ?_, fun m h => dif_neg fun ⟨f, e⟩ => h ⟨enc f, by simp [e, formatted]⟩, n, fun _ => rfl⟩
  have h : ∃ f, m = formatted ctx (enc f) := ⟨f, e⟩
  refine (dif_pos h).trans (congrArg some (inj ?_))
  simpa [formatted] using h.choose_spec.symm.trans e
end NilasRoot
