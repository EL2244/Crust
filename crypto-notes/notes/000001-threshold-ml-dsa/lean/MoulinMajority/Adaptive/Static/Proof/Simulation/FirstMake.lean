-- Counterpart under static corruption: `MoulinMajority.Proof.Simulation.FirstMake`.
import Moulin.Proof.Signer.Whole.AlgRead
import MoulinMajority.Adaptive.Static.Proof.Simulation.FirstHandBase
import MoulinMajority.Adaptive.Static.Proof.Simulation.FirstMakeAlg
import MoulinMajority.Adaptive.Static.Proof.Simulation.LinkFirst
open Moulin.Proof
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Up
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {a : PrepRun G} {κ : PrepResult G} {l : List Box.KeyState} {ρ : ℕ}

theorem added_make (ht : a.transcript.task = .keygen ρ) (aim : OutputShares) (π : Table G) (j : Party G) (x : Output) : w.added a κ aim π j x =
    vanishing a.transcript.task.committee j • (aim x - w.secrets a κ x) + (Pi.single .pad (latePad a.transcript.task π j) : OutputShares) x := by
  unfold World.added latePad
  generalize w.secrets a κ = tot
  generalize a.transcript.task = t at ht
  subst ht
  rfl
def keyAdds (w : World G) (a : PrepRun G) (κ : PrepResult G) (aim : OutputShares) (π : Table G) (u : Vals) : Party G → OutputShares :=
  w.added a κ aim π + fun j => Pi.single .wideMask (if a.transcript.task.IsLeader j then u else 0)
variable {aim aim' : OutputShares} {π π' : Table G} {u u' : Vals} (j : Party G)
theorem adds_at (ht : a.transcript.task = .keygen ρ) {x : Output} (h1 : x ≠ .pad) (h2 : x ≠ .wideMask) :
    keyAdds w a κ aim π u j x = vanishing a.transcript.task.committee j • (aim x - w.secrets a κ x) := by
  rw [keyAdds, Pi.add_apply, Pi.add_apply, added_make ht, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, add_zero, add_zero]
theorem smul_gap (c : Twin) (x y t : Vals) : c • (x - t) - c • (y - t) = c • (x - y) := by
  rw [← smul_sub, sub_sub_sub_cancel_right]
theorem gap_at (ht : a.transcript.task = .keygen ρ) {x : Output} (h1 : x ≠ .pad) (h2 : x ≠ .wideMask) :
    (keyAdds w a κ aim π u j - keyAdds w a κ aim' π' u' j) x = (vanishing a.transcript.task.committee j • (aim - aim')) x := by
  rw [Pi.sub_apply, adds_at j ht h1 h2, adds_at j ht h1 h2, smul_gap]; rfl
theorem gap_wide (ht : a.transcript.task = .keygen ρ) (h : aim .wideMask = aim' .wideMask) :
    (keyAdds w a κ aim π u j - keyAdds w a κ aim' π' u' j) .wideMask = if a.transcript.task.IsLeader j then u - u' else 0 := by
  simp only [keyAdds, Pi.sub_apply, Pi.add_apply, added_make ht, h, Pi.single_eq_same,
    Pi.single_eq_of_ne (show Output.wideMask ≠ .pad from nofun), add_zero, add_sub_add_left_eq_sub]
  split_ifs
  exacts [rfl, sub_zero _]
theorem gap_pad (ht : a.transcript.task = .keygen ρ) (h : aim .pad = aim' .pad) :
    (keyAdds w a κ aim π u j - keyAdds w a κ aim' π' u' j) .pad = latePad a.transcript.task π j - latePad a.transcript.task π' j := by
  simp only [keyAdds, Pi.sub_apply, Pi.add_apply, added_make ht, h, Pi.single_eq_same,
    Pi.single_eq_of_ne (show Output.pad ≠ .wideMask from nofun), add_zero, add_sub_add_left_eq_sub]
theorem tot_make (hG : G.Ok) (ok : a.transcript.task.Ok) (ht : a.transcript.task = .keygen ρ) (no of : ℕ) {x : Output} (h1 : x ≠ .pad) (h2 : x ≠ .wideMask) :
    ((w.due a κ s).plain no of (keyAdds w a κ aim π u)).tot x = aim x :=
  total_aimed (w := w) (κ := κ) (s := s) hG ok h1 (fun _ => by rw [ht]; rfl) fun j _ => by
    show fill a.transcript.task j _ _ x = _
    rw [← adds_at (π := π) (u := u) j ht h1 h2, ht]; rfl
theorem hides_make {C : Crowd G} {γ : Party G → OutputShares} (ht : C.t = .keygen ρ) (h : HidesMake g C γ l) : Hides g w s C γ l := by
  unfold Hides; rwa [ht]
theorem own_make (ht : a.transcript.task = .keygen ρ) (n : Fin 1301 → ℤ) :
    midOwn a.transcript.task n = fun j => Pi.single .wideMask (if a.transcript.task.IsLeader j then wideVals n else 0) := by
  funext j; unfold midOwn
  exact congrArg _ (if_congr (and_iff_right (by rw [ht])) rfl rfl)

theorem drew_make (hG : G.Ok) (ok : a.transcript.task.Ok) (ht : a.transcript.task = .keygen ρ) (hb : (w.due a κ s).base.sid.isSome)
    (hl : l.length = w.of w.committed.length) {k : Pair} (hk : k ∈ keyLaw.support) (wm wb qm ω) {m m' : Vals}
    (W) (hW : W = g (.tie (a.transcript.reply 1).sid ω)) (hm : m - m' = cut (21, 1301) (mbOf (moveOf W k.1))) (hu : u - u' = moveOf W k.1)
    (pads : ∀ j ∈ a.transcript.task.parties \ G.corrupt, latePad a.transcript.task π j = latePad a.transcript.task π' j + cut (2 ^ 21, 2 ^ 21) (((1, -1) : Twin) •
      ((if a.transcript.task.IsLeader j then moveOf W k.1 else 0) - weightIn a.transcript.task.dealers.toFinset j • vanishing a.transcript.task.committee j • moveOf W k.1))) :
    Drew g w s a κ l (l ++ [madeKey g (G.params ρ) (a.transcript.reply 1).sid k wm ω wb qm])
      (keyAdds w a κ (midKey (G.params ρ).row k qm ω m) π u)
      (keyAdds w a κ (simKey (bits (G.params ρ).row k) (opened (g (.a (rhoOf ω))) k qm) ω m') π' u') := by
  generalize ha : midKey (G.params ρ).row k qm ω m = aim
  generalize ha' : simKey (bits (G.params ρ).row k) (opened (g (.a (rhoOf ω))) k qm) ω m' = aim'
  have sec : keySecret W (G.params ρ).row k (aim - aim') := ha ▸ ha' ▸ secret_of W _ k qm ω hm _
  refine drew_of_plain (Task.plain_of_make ht) ⟨⟨_, _, _, rfl⟩, by unfold Widens; rw [ht]; exact ⟨_, rfl, rfl⟩,
    fun j => keyAdds w a κ aim π u j - keyAdds w a κ aim' π' u' j, hides_make ht ?_, fun j _ => ?_⟩
  swap
  · refine (fill_sub _ j _ _ _ (keyAdds w a κ aim π u j) _).trans (congrArg _ ?_)
    show fill a.transcript.task j _ _ = _
    rw [ht]; rfl
  have tot {x : Output} := tot_make (w := w) (κ := κ) (s := s) (aim := aim) (π := π) (u := u) hG ok ht w.committed.length
    (w.of w.committed.length) (x := x)
  generalize hC : (w.due a κ s).plain w.committed.length (w.of w.committed.length) (keyAdds w a κ aim π u) = C at tot
  have ct : C.t = a.transcript.task := hC ▸ rfl
  have co : C.of = l.length := hC ▸ hl.symm
  have cb : C.base = a.transcript.upto (a.transcript.past.length - 1) := hC ▸ rfl
  have home : a.transcript.task.committee = ρ := by rw [ht]; rfl
  have cω : C.ω = ω := funext fun i => by rw [Crowd.ω, tot (x := .seedCoin) nofun nofun, ← ha]; exact nth_fin ω i
  have cA : C.A g = g (.a (rhoOf ω)) := by rw [Crowd.A, cω]
  have cW : C.W g = W := by
    have : (a.transcript.upto (a.transcript.past.length - 1)).past ≠ [] := fun e => by
      change (Transcript.sid (a.transcript.upto _)).isSome at hb
      rw [Transcript.sid, e] at hb; cases hb
    have := List.length_pos_iff.2 this
    rw [Transcript.upto_size] at this
    rw [Crowd.W, cω, Crowd.rid, cb, Transcript.reply_upto _ (by omega), hW]
  have bk : boxKey (l ++ [madeKey g (G.params ρ) (a.transcript.reply 1).sid k wm ω wb qm]) C.of = keyAndGram (G.params ρ).row k := by
    rw [co, boxKey, List.getElem?_concat_length]; rfl
  have at' (j) {x : Output} := gap_at (w := w) (κ := κ) (aim := aim) (aim' := aim') (π := π) (π' := π') (u := u) (u' := u') j ht (x := x)
  have tz (c : Fin (6 * 256)) : (C.Tz g c).1 = opened (g (.a (rhoOf ω))) k qm c := by
    rw [Crowd.Tz, cA, tz_congr _ (tot nofun nofun) (tot nofun nofun), ← ha]
    exact (if_pos c.2).trans (tz_mid _ _ k qm ω c)
  refine ⟨fun j hj => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, by rw [co]; simp, ?_, fun key md => ?_⟩
  · rw [ct] at hj ⊢
    rw [moved_congr (at' j nofun nofun) (at' j nofun nofun), lin_moved.map_smul, sec.moved, gap_wide j ht (by rw [← ha, ← ha']; rfl),
      gap_pad j ht (by rw [← ha, ← ha']; rfl), hu, pads j hj, add_sub_cancel_left, ← cutL_apply (1301, 1301), map_add,
      cutL_apply _ (cut _ _), cut_big (by decide) (by decide), ← cutL_apply (1301, 1301) (_ • _)]
    simp only [map_smul, map_sub, cutL_apply, cut_cut, min_self]
    rw [← smul_add, sub_add_sub_cancel, sub_self, smul_zero]
  · rw [at' j (x := .seedCoin) nofun nofun, Pi.smul_apply, sec.1, smul_zero]
  · rw [tz_congr _ (at' j nofun nofun) (at' j nofun nofun), (lin_tzPoints _).map_smul, ← cutL_apply, map_smul, cutL_apply, cA,
      ← ha, ← ha', tz_secret, smul_zero]
  · rw [keyMore, at' j (x := .testBits) nofun nofun, moved_congr (at' j nofun nofun) (at' j nofun nofun), ← keyMore, (lin_keyMore _).map_smul, cW,
      sec.more, smul_zero]
  · rw [at' j (x := .key) nofun nofun, at' j (x := .tieMask) nofun nofun, sec.store, bk, ct]
  · rw [tot (x := .key) nofun nofun, bk, ← ha]; exact cut_cut ..
  · obtain ⟨b1, b2, b3⟩ := md.lives
    have bt : C.tot .testBits = ofP (nth ![(bits (G.params ρ).row k).1.toNat, (bits (G.params ρ).row k).2.toNat]) := by
      rw [tot (x := .testBits) nofun nofun, ← ha]; rfl
    rw [keyMore, bt] at b1 b2
    have lt (c : Fin (6 * 256)) : (opened (g (.a (rhoOf ω))) k qm c).val < 2 ^ 20 * q := tz c ▸ b3 c c.2
    have lv : Lives (bits (G.params ρ).row k) (opened (g (.a (rhoOf ω))) k qm) := ⟨Prod.ext (toNat_one b1) (toNat_one b2), lt⟩
    have rho : key.rho = rhoOf ω := cω ▸ md.rho
    have T : key.t = reduced (opened (g (.a (rhoOf ω))) k qm) := md.T.trans (congrArg _ (funext tz))
    obtain ⟨e, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hk
    have rg := Up.Alg.inRange_keyOf e
    refine ⟨madeKey g (G.params ρ) (a.transcript.reply 1).sid (keyOf e) wm ω wb qm, by rw [← md.of, co]; exact List.getElem?_concat_length .., by rw [md.cls, ct, home]; rfl, ?_, rg, ?_⟩
    · rw [KeyInfo.pk, rho, T]; exact if_pos lv
    · rw [rho, T]; exact (Up.reduces _ _ qm rg lt).symm

theorem _root_.MoulinMajority.Adaptive.firstMake : FirstMake := by
  intro firsts G g hG w₀ w s ds p γ l a κ I W J _ ps hn sd kind _ F F' h
  obtain ⟨ok, rid, ix, cap⟩ := first_facts firsts hG W ps hn
  obtain ⟨ρ, ht⟩ : ∃ ρ, a.transcript.task = .keygen ρ := by
    rcases e : a.transcript.task with _ | _ | _ <;> rw [e] at kind
    · exact ⟨_, rfl⟩
    · cases kind
    · cases kind
  have hl : l.length = w.of w.committed.length := (J.goes ps.grows).keys
  have hR : l.length < G.maxKeys := by
    rw [ht] at cap
    rw [hl, World.of, List.take_length]
    refine lt_of_eq_of_lt (List.countP_congr fun y _ => ?_) cap
    rcases y with ⟨⟨_ | _ | _, _⟩, _⟩ <;> simp [Task.cap]
  rw [mid_first sd ix, ideal_make ht, first_make hG ok ht hR, Up.mean_comm (unif (Table G × _))]
  refine Up.mean_mono _ fun k hk => ?_
  rw [Up.mean_comm (unif Moulin.Proof.Quotient), Up.mean_comm (unif (Table G × _))]
  simp only [Up.mean_comm (unif (Table G × (Fin 3 → Fin 2960 → Twin))) (unif Omega)]
  rw [Up.mean_comm (each (5 * 256) _)]
  refine Up.mean_mono _ fun ω _ => ?_
  simp only [Up.mean_comm (unif (Table G × (Fin 3 → Fin 2960 → Twin))) (each 21 _),
    Up.mean_comm (unif (Table G × (Fin 3 → Fin 2960 → Twin))) (unif Moulin.Proof.Quotient), Up.mean_comm (each 21 _) (unif Moulin.Proof.Quotient)]
  rw [Up.mean_comm (each (5 * 256) _)]
  refine Up.mean_mono _ fun qm _ => ?_
  simp only [Up.mean_comm (unif (Table G)) (each 1301 _)]
  rw [Up.mean_comm (unif (Fin 1301 → Twin))]
  simp only [own_make ht]
  let Wt := g (.tie (a.transcript.reply 1).sid ω)
  obtain ⟨c, hc⟩ := pads_shift_zero hG ok _ (sum_split hG ok (dealers_subset _)
    (by have := dealers_ge hG ok; rw [(dealers_card hG ok).1]; omega) (1, -1) (moveOf Wt k.1))
  let Φ (n : ℕ → ℤ) := avg (unif (Fin 1301 → Twin)) fun u => avg (unif (Table G)) fun π =>
    F (keyAdds w a κ (midKey (G.params ρ).row k qm ω (cut (21, 1301) (nth u))) π fun i => (n i : ℤ))
  refine (mean_each_add (gauss sW) 21 (5 * 256) Φ).trans_le (Up.mean_mono _ fun wm _ => Up.mean_mono _ fun wb _ => ?_)
  let pr : (Fin 3 → Fin 2960 → Twin) →+ (Fin 1301 → Twin) := ⟨⟨fun u i => u 0 (i.castLE (by decide)), rfl⟩, fun _ _ => rfl⟩
  have onto : Surjective pr := fun u => ⟨fun _ i => nth u i, funext fun i => nth_fin u i⟩
  have cutpr (u : Fin 3 → Fin 2960 → Twin) : cut (21, 1301) (nth (pr u)) = cut (21, 1301) (nth (u 0)) := by
    funext i
    refine Prod.ext (if_ctx_congr Iff.rfl (fun c => ?_) fun _ => rfl) (if_ctx_congr Iff.rfl (fun c => ?_) fun _ => rfl)
    · have c : i < 21 := c
      rw [nth_eq, nth_eq, dif_pos (show i < 1301 by omega), dif_pos (show i < 2960 by omega)]; rfl
    · have c : i < 1301 := c
      rw [nth_eq, nth_eq, dif_pos c, dif_pos (show i < 2960 by omega)]; rfl
  simp only [Φ]
  rw [← Up.mean_unif_onto pr onto, mean_lift (fun _ => ![toFin 2960 (mbOf (moveOf Wt k.1)), 0, 0]) (fun _ => c)
    (fun _ _ => rfl) fun _ _ => rfl]
  refine Up.mean_mono _ fun x _ => h _ _ _ ?_
  rw [cutpr]
  exact drew_make hG ok ht (by rw [rid]; rfl) hl hk wm wb qm ω Wt rfl (cut_nth_add (by decide) (by decide) _ _)
    (wide_less _) (hc x.1)
end MoulinMajority.Adaptive.Up
