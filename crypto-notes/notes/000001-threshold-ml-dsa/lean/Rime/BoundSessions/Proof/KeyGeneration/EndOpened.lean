import Rime.BoundSessions.Proof.KeyGeneration.EndSign
import Rime.Proof.Functions
open Common.Hop
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box' Fit Twin Twin.of_calls Twin.«over» Twin.«then» TwinO TwinO.«over» TwinO.«then» imageAt images twinO_discard twinO_fail twinO_ite twinO_pure twin_each twin_ite twin_pure twin_sample unmask)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Ending
export Rime.Keygen.Ending (mem_led merge)
end Rime.BoundSessions.Keygen.Ending
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Rime.BoundSessions.Keygen.Ending
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {g₁ : (z : _) → Below T z} {g : (z : _) → Both T z}
  {b : Box' T} {vs : Party G → G.W.identity.VK} {d : Dealt.State T}
theorem opened_sure (I : Inv C' ld g₁ g b vs d) (x) {r}
    (h : some r ∈ (fixed (fun z => g (.inl z)) (act C' ld 13 b (.opened x)).run).support) : d.img = some r.1 := by
  have n' (V) : NoDraw (each G.n fun j => (fun r => (r.1, List.ofFn r.2)) <$> if dealtBy j = [] then pure 0 else read C' ld 13 b (.image V j (x j))) :=
    noDraw_each fun j => noDraw_map _ (by split_ifs; exacts [trivial, read_noDraw ..])
  have n : NoDraw (act C' ld 13 b (.opened x)).run :=
    noDraw_optionBind trivial fun _ => noDraw_optionBind trivial fun _ => noDraw_optionBind (must_noDraw _) fun _ =>
      noDraw_optionBind (up_noDraw (n' _)) fun _ => noDraw_optionBind (must_noDraw _) fun _ =>
      noDraw_optionBind trivial fun _ => noDraw_optionBind (must_noDraw _) fun _ => trivial
  rw [fixed_eval _ n, PMF.mem_support_pure_iff, eq_comm] at h
  simp only [act, eval_optionBind, got_eval, up_eval, Option.bind_eq_some_iff, Option.bind_some, must_eval, eval_optionPure, eval_each, eval_map] at h
  obtain ⟨⟨V, ims, di, y⟩, hi, l, hl, -, hs, -, hd, img, hu, -, -, e⟩ := h
  obtain ⟨x', l', img', a₁, a₂, a₃, a₄, -, a₅⟩ := I.shown (by simp [hs])
  obtain rfl : (V, ims, di, y) = x' := by simpa [hi] using a₁
  obtain rfl : l = l' := by simpa [hl] using a₂
  obtain ⟨-, l₁, l₂⟩ := I.image _ hi
  rw [← Option.some.inj e, a₄]; congr 1; funext C; rw [a₅]
  simp only [unmask] at hu
  split_ifs at hu with ok
  have ok := ok C
  obtain rfl := Option.some.inj hu
  rcases hc : dealer C with _ | j
  · simp [hc] at ok
  have m := mem_led hc
  have k := List.idxOf_lt_length_of_mem m
  have ne : dealtBy j ≠ [] := List.ne_nil_of_mem m
  by_cases e : j = ld
  · subst e
    dsimp only at l₁ l₂ a₃
    simp [hc, a₃, ne, read, hi, hs, List.getElem?_eq_getElem (l₂ ▸ k), List.getElem?_eq_getElem (l₁ ▸ k), k]
  · have p := hd j ne
    obtain ⟨u, hu', p⟩ := Option.map_eq_some_iff.1 p
    simp only [read, hi, e, false_and, and_false, if_false, readImage, Nat.reduceLeDiff, if_true, ne, eval_bind, eval_pure] at p
    simp [hc, e, imageAt, padsOf, hu', ne, read, hi, readImage]
    rw [p]
theorem opened_sim (L : Link g₁ (fun z => g (.inl z)) fun z => g (.inr z)) (I : Inv C' ld g₁ g b vs d) (x) : Sim C' ld g₁ g vs d (refuse C' ld 13 (merge C' ld b d) (.opened x)) (finish C' ld (.opened x) (b, vs)) := by
  by_cases s : b.si.isSome
  · obtain ⟨y, _, _, e, -, -, -, k, -⟩ := I.shown s
    refine sim_twin L I _ (Rl := fun r r' => r = (r'.1, merge C' ld r'.2 d) ∧ r'.2 = { b with img := some r'.1 }) ?_ fun _ r' e m => ⟨e.1, e.2 ▸
      ⟨I.rho, I.A, I.ok, I.lost, I.won, I.vs, I.ks, I.piece, I.seen, I.image, I.hid, I.shown, by simpa using opened_sure I x m, I.sent⟩⟩
    simp only [act, read_merge I]
    have e' : (merge C' ld b d).image = b.image := by simp only [merge, e, Option.map_some, k]
    simp only [e']
    simp only [merge]
    repeat' first
      | intro _ | with_reducible rfl | with_reducible exact twinO_got' _
      | with_reducible exact twinO_fail | with_reducible exact twinO_pure rfl | with_reducible exact twin_sample _ | with_reducible exact twin_pure rfl | exact twinO_pure ⟨by simp only [e, Option.map_some, k], rfl⟩ | exact read_twin ..
      | apply twinO_up | apply twinO_discard | apply twinO_must | apply twinO_ite | apply twin_ite | apply twin_each
      | with_reducible apply TwinO.then | with_reducible apply TwinO.over | with_reducible apply Twin.then | with_reducible apply Twin.over
      | exact Twin.of_calls ⟨Nat.le_of_eq rfl, fun _ => trivial⟩ | apply TwinO.then
  · exact sim_of I _ fun _ _ _ => worthO_got_le fun _ _ => worthO_got_le fun _ _ => worthO_must_le fun (h : b.si = _) => by simp [h] at s
theorem step_sim {w} (fit : Fit T C' ld w) (L : Link g₁ (fun z => g (.inl z)) fun z => g (.inr z)) (I : Inv C' ld g₁ g b vs d) :
    ∀ x, Sim C' ld g₁ g vs d (answer C' ld 13 x (merge C' ld b d)) (finish C' ld x (b, vs))
  | .pub z => pub_sim L I z
  | .own .. => sim_plain L I _ (own_twin ..) | .make .. => sim_plain L I _ (make_twin ..) | .watch _ => sim_plain L I _ (watch_twin ..)
  | .draw .. => sim_plain L I _ (draw_twin ..) | .deal .. => sim_plain L I _ (deal_twin ..) | .dealt .. => sim_plain L I _ (dealt_twin ..)
  | .ek .. => sim_plain L I _ (ek_twin ..) | .dec .. => sim_plain L I _ (dec_twin ..) | .coinDig => sim_plain L I _ (coinDig_twin ..)
  | .star _ => sim_plain L I _ (star_twin ..) | .toss .. => sim_plain L I _ (toss_twin ..) | .send .. => sim_plain L I _ (send_twin ..)
  | .take .. => sim_plain L I _ (take_twin ..) | .kid _ => sim_plain L I _ (kid_twin ..) | .ids .. => sim_plain L I _ (ids_twin ..)
  | .close .. => sim_plain L I _ (close_twin ..)
  | .seen c => seen_sim L I c | .vs a => vs_sim I a | .guessKid .. => guessKid_sim I _ _ | .tries => tries_sim I
  | .image .. => image_sim I _ _ | .guessSi _ => guessSi_sim I _ | .showSi l => showSi_sim fit L I l | .opened x => opened_sim L I x
  | .load .. => load_sim I _ _ _ | .name .. => name_sim I _ _ | .request .. => request_sim fit L I _ _ _ _ | .quit => quit_sim I
  | .lock .. => sim_plain L I _ (lock_twin ..)
end Rime.BoundSessions.Keygen.Ending
