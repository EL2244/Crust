import Refine.Rime87.Statement.Game
import Refine.Rime87.Proof.GameDraws
import Common.Hops.Proof.LawVal
import Common.Tools.Prog
import Common.Tools.Mean
/-! # The model's side of the game at fixed tables, and the counts of the front -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie
variable [Form] [Shown]
set_option linter.unusedSectionVars false
open Classical Function MeasureTheory Common Common.Hop
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {α β δ : Type} (g : Tables φ κ)

theorem spotBytes_injective : Injective spotBytes := by
  rintro ⟨a, r, s⟩ ⟨a', r', s'⟩ h
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp [B.bytes])
  simp only [List.cons.injEq, and_true] at h2
  have e1 := congrArg Fin.val h2.1; have e2 := congrArg Fin.val h2.2
  simp only [Fin.val_ofNat] at e1 e2
  have := r.isLt; have := r'.isLt; have := s.isLt; have := s'.isLt
  rw [show a = a' from List.ofFn_injective h1, show r = r' from Fin.ext (by omega), show s = s' from Fin.ext (by omega)]
theorem cut_stream {n : ℕ} (o : B n) : (Whole.stream o).cut 0 n = o := by
  funext i; simp [Encoding.Stream.cut, Whole.stream]
theorem text_value (v : δ) (z : Ora (T φ κ)) : value g v ((face φ κ).text z) = oracle g.oracles z := by
  cases z with
  | a rho =>
    have (p : Wide.Spot) : (g.oracles.shake128 (spotBytes p)).cut 0 1344 = g (.inl p) := by
      have e : ∃ p', spotBytes p' = spotBytes p := ⟨p, rfl⟩
      simp only [Tables.oracles, dif_pos e]; rw [spotBytes_injective e.choose_spec]; exact cut_stream _
    show value g v (Wide.expandA Wide.shake rho >>= fun a => Prog.ret a) = _
    simp only [value_bind, value_ret, Wide.expandA, value_each, Wide.shake]
    funext r s; simp only [oracle, Oracles.matrix, this]; rfl
  | _ => rfl
attribute [local irreducible] each in
theorem text_still (z : Ora (T φ κ)) : NoDraw ((face φ κ).text z) := by
  cases z with
  | a rho =>
    show NoDraw (Wide.expandA Wide.shake rho >>= fun a => Prog.ret a)
    unfold Wide.expandA
    refine noDraw_bind (noDraw_each (n := 8) fun r => noDraw_each (n := 7) fun s => ?_) fun _ => trivial
    exact fun _ => trivial
  | _ => exact fun _ => trivial
theorem value_text (v : δ) (p : X (T φ κ) α) : value g v (p.via (face φ κ).text) = value (oracle g.oracles) v p := by
  rw [value_via]; simp only [text_value]
theorem law_once [Fintype δ] [Nonempty δ] {p : X (T φ κ) α} (h : Once δ p) :
    fixed g (p.via (face φ κ).text) = (unif δ).map fun v => value (oracle g.oracles) v p := by
  rw [once_law g _ (once_via text_still h)]; simp only [value_text]
theorem law_still {p : X (T φ κ) α} (h : NoDraw p) : fixed g (p.via (face φ κ).text) = .pure (value (oracle g.oracles) () p) := by
  rw [still_law g () _ (noDraw_via h text_still), value_text]

/-- The model's answer to a move on the fresh bytes τ. -/
def answerAt (O : Oracles φ κ) (τ : Key × Seed) : (y : Model.Move ρ (φ.world87 κ)) → Model.State ρ (φ.world87 κ) → y.Reply × Model.State ρ (φ.world87 κ)
  | .request n y, m => value (oracle O) τ.2 (Model.answer tests (.request n y) m)
  | y, m => value (oracle O) τ.1 (Model.answer tests y m)
theorem unif_fst : (unif (Key × Seed)).map Prod.fst = unif Key := by
  rw [unif_prod, PMF.map_bind]; simp only [PMF.map_comp]
  exact (congrArg _ (funext fun a => PMF.map_const _ a)).trans (PMF.bind_pure _)
theorem unif_snd : (unif (Key × Seed)).map Prod.snd = unif Seed := by
  rw [unif_prod, PMF.map_bind]; simp only [PMF.map_comp]
  exact (congrArg _ (funext fun _ => PMF.map_id _)).trans (PMF.bind_const _ _)
theorem answer_law (y : Model.Move ρ (φ.world87 κ)) (m : Model.State ρ (φ.world87 κ)) :
    fixed g ((Model.answer tests y m).via (face φ κ).text) = (unif (Key × Seed)).map fun τ => answerAt g.oracles τ y m := by
  have k (h : Once Key (Model.answer tests y m)) : fixed g ((Model.answer tests y m).via (face φ κ).text) =
      (unif (Key × Seed)).map fun τ => value (oracle g.oracles) τ.1 (Model.answer tests y m) := by
    rw [law_once g h, ← unif_fst, PMF.map_comp]; rfl
  cases y with
  | request n y =>
    have h : Once Seed (Model.answer tests (.request n y) m) := by
      simp only [Model.answer]; split
      · exact once_map (once_via (fun x => by cases x <;> first | exact noDraw_call _ | exact noDraw_pure _) (once_session _ _ _ _))
      · trivial
    rw [law_once g h, ← unif_snd, PMF.map_comp]; simp only [answerAt, Function.comp_def]
  | «name» p => exact k trivial
  | start i => exact k (by simp only [Model.answer]; repeat' split
                           exacts [once_early (once_round1 _ _ _) fun _ => trivial, trivial, trivial])
  | deliver n r => exact k (by simp only [Model.answer]; split
                               exacts [once_of_still (noDraw_bind (calm_round ..).still fun _ => trivial), trivial])
  | recover i r => exact k (by simp only [Model.answer]; repeat' split
                               exacts [once_of_still (noDraw_bind (calm_recover ..).still fun _ => trivial), trivial, trivial])
  | ack i gid => exact k (by simp only [Model.answer]; split
                             exacts [once_early once_sample fun _ => noDraw_map _ (calm_sign ..).still, trivial])
end Rime.Mldsa87.MaskedForm.Tie
