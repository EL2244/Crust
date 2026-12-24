import Rime.Mldsa87.Witness.GameControls.SeizeStep
open Rime.Mldsa87.MaskedForm.Model
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Witness.Controls
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Live hiding Fair Flat Keyed Sound Sure Toy Width accept_zero bit_ofBits check_zero cross_zero energy_zero fine fineBall fine_admissible fine_ball fine_energy fine_small fine_weight hide_ones hide_zero hide_zeros image_zero lead_some length_others mem_above mem_below mem_led mem_others mem_parts ofBits recovered samp_of samp_when samp_zero samp_zeroStr scale_zero scaled_zero secret_le secret_pos sent_le shareOf_zero started toyF toyH toyTable toyTable_support toyWorld use_id use_piece val val_H val_all val_bind val_discard val_expand val_failure val_ite val_keyId val_map val_mapM val_mapM' val_mapM_none val_need val_piece val_pure val_test val_test_some value_zero vec_zero wide_of_zero wide_one wide_read_zero wide_xor_self wide_xor_zero widths zeroAns zeroBits zeroStr zero_wide_xor zero₁ zero₂ zero₃ zero₄ zero₅ zero₆ zero₇
open Rime.Mldsa87.Live hiding Claims Fair Keyed Sound Wins recovered started
open Rime.Mldsa87.MaskedForm.Live
attribute [local irreducible] keyCheck gaussianSample
variable {ρ : Row} {W : World ρ.n} (g : (z : Ora (signer ρ W)) → z.Ans) (p : Description (setting ρ W)) (seed : Key)
theorem step {c : Prop} {d : Decidable c} {β : Type} {f : Unit → Option β} {r} (h : c) (k : f () = r) :
    (@ite _ c d (some ()) none).bind f = r := by rw [if_pos h]; exact k
theorem secret_pair (i j : Party (setting ρ W)) (hj : j ∈ others i) (root : Key) (κ : Party (setting ρ W) → Key) (l : List Key) :
    (root :: (others i).map κ ++ l).getD (1 + (others i).idxOf j) 0 = κ j := by
  have := List.idxOf_lt_length_of_mem hj
  rw [Nat.add_comm, List.cons_append, List.getD_cons_succ, List.getD_append _ _ _ _ (by simpa using this),
    List.getD_eq_getElem?_getD, map_idx hj]; rfl
theorem secret_seed (i : Party (setting ρ W)) (root : Key) (κ : Party (setting ρ W) → Key) (n k : ℕ) :
    (root :: (others i).map κ ++ .replicate n 0).getD (1 + (ρ.n - 1) + k) 0 = 0 := by
  have e : ((others i).map κ).length = ρ.n - 1 := by rw [List.length_map]; exact length_others i
  rw [show 1 + (ρ.n - 1) + k = (ρ.n - 1 + k) + 1 by omega, List.cons_append, List.getD_cons_succ,
    List.getD_append_right _ _ _ _ (by omega), List.getD_eq_getElem?_getD, getD_zero]
theorem val_load (last : ∀ j, j ≤ W.h) (P : Public (setting ρ W)) (root : Key) (κ : Party (setting ρ W) → Key) (n : ℕ) (E)
    (h₁ : idAt g (Prod.fst (g (.h (.rootKey root)))) P.sid W.h W.h = (P.ids W.h).1)
    (h₂ : ∀ j, j < W.h → (P.ids j).2.1[(above (G := setting ρ W) j).idxOf W.h]? = some (idAt g (κ j) P.sid W.h j))
    (h₃ : Live.val g (pieces P.sid) = some E) (h₄ : ∀ C, W.h ∉ C.1 → image (g (.a P.rho)) (E C) = P.img C) :
    ∃ a, Live.val g (load P W.h (root :: (others (G := setting ρ W) W.h).map κ ++ .replicate n 0)) = some a := by
  simp only [pieces, val_bind, val_test, val_pure] at h₃
  obtain ⟨L, e₁, e₂⟩ := Option.bind_eq_some_iff.1 h₃
  rw [ite_bind] at e₂
  split at e₂ <;> cases e₂
  rename_i c
  have s₀ : (root :: (others (G := setting ρ W) W.h).map κ ++ .replicate n 0).getD 0 0 = root := rfl
  have s₁ := fun j hj => secret_pair W.h j hj root κ (.replicate n 0)
  have s₂ := secret_seed W.h root κ n
  generalize root :: (others (G := setting ρ W) W.h).map κ ++ .replicate n 0 = sec at s₀ s₁ s₂
  simp only [load, val_bind, val_H, val_expand, Option.bind_some, val_test, val_idAt, if_true, val_all, val_pure, s₂]
  rw [e₁]
  refine ⟨_, step ⟨s₀ ▸ h₁, fun n => (n trivial).elim⟩ (step (fun j hj => if_pos ?_) (step (fun C hC => h₄ C (mem_held.1 hC))
    (step c rfl)))⟩
  have ne := mem_others.1 hj
  rw [min_eq_right (last j), max_eq_left (last j), if_pos ⟨trivial, ne⟩, s₁ j hj]
  exact h₂ j (lt_of_le_of_ne (last j) ne)
theorem val_four (w : WorksIn g) (t : 1 ≤ ρ.t ∧ ρ.t ≤ ρ.n) (last : ∀ j, j ≤ W.h) (hl : dealtBy (G := setting ρ W) W.h = []) (em run rs vw₂ vw₃ rho sid)
    (e₃ : Party (setting ρ W) → ThirdEntry (setting ρ W)) (ps got) (im : PieceSet (setting ρ W) → Vec 8 Fq) (E) (e : Party (setting ρ W) → Option Seed)
    (h₀ : ∀ j, e j = if dealtBy j = [] then none else some 0)
    (h₁ : ∀ j, (e₃ j).images = if dealtBy j = [] then none else some (Prod.fst (g (.h (.image vw₂ j 0))),
      List.zipWith Wide.xor ((dealtBy j).map fun C => Wide.of (im C)) (List.ofFn (Prod.snd (g (.h (.image vw₂ j 0)))))))
    (h₂ : (e₃ W.h).rootId = idAt g (Prod.fst (g (.h (.rootKey (g (.h (.dealDraw rs .root))))))) sid W.h W.h)
    (h₃ : ∀ j, j < W.h → (e₃ j).pairIds[(above (G := setting ρ W) j).idxOf W.h]? = some (idAt g (g (.h (.pairKey (ps j)))) sid W.h j) ∧
      ∀ k, List.getD (got j) k 0 = 0)
    (h₄ : Live.val g (pieces sid) = some E) (h₅ : ∀ C, W.h ∉ C.1 → image (g (.a rho)) (E C) = im C) :
    let pub : Public (setting ρ W) := ⟨rho, sid, fun j => ((e₃ j).rootId, (e₃ j).pairIds, (e₃ j).sessionKey), im⟩
    ∃ vw₄ b s, (Prod.fst b).length = 32 * secretLength (G := setting ρ W) W.h ∧
      W.identity.verify (W.identity.gen (g (.h (.identity seed)))).1 (context "certify") (B.bytes (g (.h (.certify
        (g (.h (.group (g (.h (.description p))) vw₄ (g (.h (.publicValues pub)))))) (number (G := setting ρ W) W.h) b)))) s ∧
      Live.val g (Model.round ⟨false, em⟩ p seed W.h (.four run rs vw₂ vw₃ rho sid e₃ ps got none) (.four e)) =
        some (.certification vw₄ pub (b, s), none) := by
  intro pub
  let pads (j : Party (setting ρ W)) : List Wide := if dealtBy j = [] then [] else List.ofFn (Prod.snd (g (.h (.image vw₂ j 0))))
  have img (C : PieceSet (setting ρ W)) : (do
      let j ← dealer C; let k := (dealtBy j).idxOf C
      Wide.read (Wide.xor (← (← (e₃ j).images).2[k]?) (← (← ((parties (setting ρ W)).map pads)[j.val]?)[k]?))) = some (im C) := by
    obtain ⟨j, hj⟩ := lead_some (G := setting ρ W) t.1 t.2 C
    have m := mem_led hj
    have l := List.idxOf_lt_length_of_mem m
    have q : ((parties (setting ρ W)).map pads)[j.val]? = some (pads j) := by rw [List.getElem?_map]; simp [parties]
    simp only [hj, Option.bind_eq_bind, Option.bind_some, q]
    simp [h₁, List.ne_nil_of_mem m, pads, l, wide_xor_xor, read_of]
  let vw₄ := viewAt g vw₃ 4 fun j => .four (e j)
  let gid : Dig := g (.h (.group (g (.h (.description p))) vw₄ (g (.h (.publicValues pub)))))
  let l : List Key := g (.h (.dealDraw rs .root)) :: (others (G := setting ρ W) W.h).map (fun j => g (.h (.pairKey (ps j)))) ++
    .replicate (held (G := setting ρ W) W.h).length 0
  have len : (flat l).length = 32 * secretLength (G := setting ρ W) W.h := by
    rw [flat_length]; simp only [l, secretLength, List.cons_append, List.length_cons, List.length_append, List.length_map,
      List.length_replicate, length_others, if_true]; omega
  have le : (flat l).length ≤ 32 * (setting ρ W).width := len ▸ Nat.mul_le_mul_left _ (secret_le _)
  let mac : Dig := g (.h (.mac seed gid (number (G := setting ρ W) W.h) (flat l)))
  let b : Box := (xorBytes (flat l) (B.bytes (g (.h (.box seed mac)))), mac)
  obtain ⟨s, e₁, e₂⟩ := sign_some g seed w "certify" (g (.h (.certify gid (number (G := setting ρ W) W.h) b))) run vw₄ (said_certify ..)
  obtain ⟨a, ld⟩ := val_load g last pub _ (fun j => g (.h (.pairKey (ps j)))) (held (G := setting ρ W) W.h).length E h₂.symm
    (fun j hj => (h₃ j hj).1) h₄ h₅
  refine ⟨vw₄, b, s, (xorBytes_length (m := 32 * (setting ρ W).width) le _).trans len, e₂, ?_⟩
  simp only [Model.round, val_bind, val_H, val_test, val_viewAt, Option.bind_some, val_pure]
  rw [if_pos ⟨by rw [h₀, if_pos hl], fun j => by rw [h₀]; split <;> simp [*]⟩, Option.bind_some, val_mapM g _ _ pads fun j _ => by
    rw [h₀]; unfold pads; split
    · rfl
    · simp only [Option.elim_some, val_bind, val_H, Option.bind_some, val_test, *, if_false, Option.map_some, if_true, val_pure]]
  have himg := funext fun C => congrArg (Option.getD · 0) (img C)
  beta_reduce at himg
  rw [Option.bind_some, himg]
  simp only [Option.bind_some, img, Option.isSome_some, implies_true, if_true, Option.getD_some]
  rw [val_mapM g _ _ (fun j => g (.h (.pairKey (ps j)))) fun _ _ => rfl, Option.bind_some,
    val_mapM g (held _) _ (fun _ => 0) fun C hC => ?_, Option.bind_some, List.map_const']
  · erw [val_unbox g seed gid _ le, Option.bind_some, keys_flat, val_discard, ld, e₁]
    exact step nofun rfl
  obtain ⟨j, hj⟩ := lead_some (G := setting ρ W) t.1 t.2 C
  have ne : j ≠ W.h := fun e => List.ne_nil_of_mem (mem_led hj) (e ▸ hl)
  simp only [hj, if_neg ne, val_pure, (h₃ j (lt_of_le_of_ne (last j) ne)).2]
end Rime.Mldsa87.MaskedForm.Witness.Controls
