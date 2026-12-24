import Rime.Witness.Controls.SeizeCertify
import Rime.Witness.InnerControls.KeyBase
/-! # The rounds of an honest party that deals no piece -/
open Common Rime.Model
noncomputable section
namespace Rime.Witness.Controls.Tight
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live
open Shared.Games.Roster.Core.Wit (path_bind_iff)
attribute [local irreducible] keyCheck gaussianSample
variable {ρ : Row} {W : World ρ.n} (g : (z : Ora (signer ρ W)) → z.Ans) (p : Description (setting ρ W)) (seed : Key) {i : Party (setting ρ W)}
theorem led_none (t : 1 ≤ ρ.t) (h : ρ.t ≤ i.val) : dealtBy i = [] := by
  refine List.filter_eq_nil_iff.2 fun C _ e => ?_
  have e : dealer C = some i := by simpa using e
  have s : Iio i ⊆ C.1 := fun j hj => by
    by_contra c
    obtain ⟨-, k, hk, e', f⟩ := List.find?_eq_some_iff_getElem.1 e
    have : k = i.val := by simpa using congrArg Fin.val e'
    have := f j.val (this ▸ (mem_Iio.1 hj : j < i))
    simp [c] at this
  have := card_le_card s
  rw [C.2, Fin.card_Iio] at this
  change i.val ≤ ρ.t - 1 at this; omega
theorem sent_none (hl : dealtBy i = []) (k) : Rime.sent i k = [] := by rw [Rime.sent, hl]; rfl
def firstAt (i : Party (setting ρ W)) (nonce : Key) (rs : Dig) : FirstEntry := ⟨nonce, g (.h (.coin (g (.h (.description p))) i (g (.h (.dealDraw rs .coin))))),
  (above i).map fun k => g (.h (.dealDigest (g (.h (.description p))) i k []))⟩
theorem path_round1 (hl : dealtBy i = []) {o} (c : Lifted.OneH.Live.Path g (round1 p seed i).run o) : ∃ run rs nonce,
    o = some (.one (firstAt g p i nonce rs), .one run rs (firstAt g p i nonce rs)) := by
  obtain ⟨r, -, c⟩ := c
  let pid : Dig := g (.h (.description p)); let run : Dig := g (.h (.run seed pid r)); let rs : Dig := g (.h (.draw run pid .role))
  have k : Live.val g ((above i).mapM fun j => do H (.dealDigest pid i j (← dealSeeds rs i j))) =
      some ((above i).map fun k => g (.h (.dealDigest pid i k []))) :=
    val_mapM _ _ _ _ fun j _ => by rw [val_bind, dealSeeds, sent_none hl]; rfl
  have s : Sure (T := signer ρ W) ((above i).mapM fun j => do H (.dealDigest pid i j (← dealSeeds rs i j))) :=
    Sure.mapM _ fun _ => Sure.bind (Control.sure_payload _ _ _) fun _ => Sure.H _
  obtain ⟨u, c₁, c₂⟩ := path_bind_iff.1 (show Lifted.OneH.Live.Path g (OptionT.run ((above i).mapM fun j => do
    H (.dealDigest pid i j (← dealSeeds rs i j))) >>= _) o from c)
  obtain rfl : u = _ := (path_sure s c₁).trans k
  exact ⟨run, rs, _, Eq.symm c₂⟩
section
variable (i) (run rs vw sid : Dig) (e : Party (setting ρ W) → SecondEntry (setting ρ W) × W.identity.Sig)
def encAt (k : Party (setting ρ W)) : W.kem.CT × Key := W.kem.enc (e k).1.ek (g (.h (.draw run vw (.m (number k) (e k).1.ek))))
def psAt (k : Party (setting ρ W)) : Dig := g (.h (.pair (encAt g run vw e k).2 vw (number i) (number k) (encAt g run vw e k).1))
def outAt (k : Party (setting ρ W)) : Parcel (setting ρ W) × Dig × Dig :=
  (((encAt g run vw e k).1, []), g (.h (.tag (psAt g i run vw e k) [])), g (.h (.give (psAt g i run vw e k))))
def thirdAt : ThirdEntry (setting ρ W) := ⟨(above i).map fun k => (outAt g i run vw e k).2.1,
  idAt g (Prod.fst (g (.h (.rootKey (g (.h (.dealDraw rs .root))))))) sid i i,
  (above i).map fun k => idAt g (g (.h (.pairKey (outAt g i run vw e k).2.2))) sid i k, none, none⟩
def upperAt (j : Party (setting ρ W)) : Dig := (((above i).map (outAt g i run vw e))[(above i).idxOf j]?.map (·.2.2)).getD 0
end
theorem val_two (hl : dealtBy i = []) (em run rs vw₁ e₁ mine) (e : Party (setting ρ W) → SecondEntry (setting ρ W) × W.identity.Sig) (h₁ : e i = mine)
    (h₂ : ∀ j, W.identity.verify (p.keys j) (context "round") (B.bytes (g (.h (.round vw₁ 2 (number j) (g (.h (.entry (.two (e j).1)))))))) (e j).2)
    (h₃ : ∀ j, W.kem.valid (e j).1.ek) (h₄ : ∀ j, g (.h (.coin (g (.h (.description p))) j (e j).1.coin)) = (e₁ j).coin) :
    let vw := viewAt g vw₁ 2 fun j => .two (e j).1; let r : Key × Dig := g (.h (.rho vw₁ fun j => (e j).1.coin))
    Live.val g (Model.round ⟨false, em⟩ p seed i (.two run rs vw₁ e₁ mine) (.two e)) =
      some (.three (thirdAt g i run rs vw r.2 e) ((above i).map fun k => (outAt g i run vw e k).1),
        some (.three run rs vw₁ vw e₁ r.1 r.2 (upperAt g i run vw e) (thirdAt g i run rs vw r.2 e))) := by
  intro vw r
  simp only [Model.round, val_bind, val_H, Option.bind_some, val_test, val_all, val_viewAt, val_pure, hl, h₁, h₂, h₃, h₄,
    if_true, implies_true, val_expand, List.mapM_nil, val_idAt]
  rw [val_mapM g (above i) _ (outAt g i run vw e) fun j _ => by
      simp only [val_bind, val_H, Option.bind_some, dealSeeds, sent_none hl, List.mapM_nil, val_test, Bool.false_eq_true, false_imp_iff, if_true, val_pure]; rfl,
    Option.bind_some, val_mapM g _ _ (fun y => idAt g (g (.h (.pairKey y.2.2.2))) r.2 i y.1) fun _ _ => rfl, Option.bind_some]
  have z : ((above i).zip ((above i).map (outAt g i run vw e))).map (fun y => idAt g (g (.h (.pairKey y.2.2.2))) r.2 i y.1) =
      (above i).map fun j => idAt g (g (.h (.pairKey (outAt g i run vw e j).2.2))) r.2 i j := by
    rw [List.zip_map_right, List.zip_eq_zipWith, List.zipWith_self, List.map_map, List.map_map]; rfl
  rw [z, List.map_map, List.map_map]; rfl
theorem below_none {j : Party (setting ρ W)} (a : i ≤ j) : (Rime.below i)[j.val]? = none := by
  by_contra c
  obtain ⟨k, e⟩ := Option.ne_none_iff_exists'.1 c
  have m := mem_below.1 (List.mem_of_getElem? e)
  have := (List.getElem?_inj (List.getElem?_eq_some_iff.1 e).1 ((List.nodup_finRange _).filter _)).1 (e.trans (below_get m).symm)
  exact absurd (m.trans_le a) (by rw [Fin.lt_def, this]; exact lt_irrefl _)
theorem val_three (hl : dealtBy i = []) (x run rs vw₁ vw₂ e₁ rho sid upper mine) (e : Party (setting ρ W) → ThirdEntry (setting ρ W)) (parcel)
    (ps : Party (setting ρ W) → Dig) (h₁ : e i = mine)
    (h₂ : ∀ j, (e j).tags.length = (above j).length ∧ Rime.Listed j (e j).pairIds (e j).sessionKey ∧
      (e j).images.map (·.2.length) = if dealtBy j = [] then none else some (dealtBy j).length)
    (h₃ : ∀ j < i, (Prod.snd (parcel j)).length = (Rime.sent j i).length ∧
      g (.h (.pair (W.kem.dec (W.kem.gen (g (.h (.draw run vw₁ .kem)))).2 (parcel j).1) vw₂ (number j) (number i) (parcel j).1)) = ps j ∧
      (e j).tags[(above j).idxOf i]? = some (g (.h (.tag (ps j) (parcel j).2))) ∧ hide (parcel j).2 (g (.h (.pad (ps j)))) = zeros (W := W) j i ∧
      (FirstEntry.deal (e₁ j) j i) = some (g (.h (.dealDigest (g (.h (.description p))) j i (zeros (W := W) j i))))) :
    ∃ give got, (∀ j, give j = if j < i then g (.h (.give (ps j))) else upper j) ∧ (∀ j k, List.getD (got j) k 0 = 0) ∧
      Live.val g (Model.round x p seed i (.three run rs vw₁ vw₂ e₁ rho sid upper mine) (.three e parcel)) =
      some (.four none, some (.four run rs vw₂ (viewAt g vw₂ 3 fun j => .three (e j)) rho sid e give got none)) := by
  let φ (j) : List Key × Dig := (zeros (W := W) j i, g (.h (.give (ps j))))
  refine ⟨fun j => (((Rime.below i).map φ)[j.val]?.map (·.2)).getD (upper j),
    fun j => (((Rime.below i).map φ)[j.val]?.map (·.1)).getD [], fun j => ?_, fun j k => ?_, ?_⟩
  · split
    · next l => simp [below_get l, φ]
    · next l => simp [below_none (not_lt.1 l)]
  · by_cases l : j < i
    · simp [below_get l, φ, zeros, List.getD_eq_getElem?_getD]
    · simp [below_none (not_lt.1 l)]
  simp only [Model.round, val_bind, val_H, Option.bind_some, val_test, val_viewAt, val_pure, hl, if_true]
  rw [if_pos ⟨h₁, fun j hj => (h₃ j (mem_below.1 hj)).1, h₂⟩, Option.bind_some, val_mapM g _ _ φ fun j hj => ?_]
  · rfl
  obtain ⟨-, a, b, c, d⟩ := h₃ j (mem_below.1 hj)
  simp only [val_bind, val_H, Option.bind_some, val_test, val_pure, a, b, d, if_true, φ]
  rw [← c, if_pos rfl]; rfl
theorem val_load (P : Public (setting ρ W)) (root : Key) (κ : Party (setting ρ W) → Key) (n : ℕ) (N : PieceSet (setting ρ W) → Fin 64 × Pair)
    (h₁ : idAt g (Prod.fst (g (.h (.rootKey root)))) P.sid i i = (P.ids i).1)
    (h₂ : ∀ j ≠ i, (P.ids (min i j)).2.1[(above (min i j)).idxOf (max i j)]? = some (idAt g (κ j) P.sid i j))
    (h₃ : ∀ C, Live.val g (piece 0 P.sid C) = some (N C)) (h₄ : ∀ C, i ∉ C.1 → Common.image (g (.a P.rho)) (N C).2 = P.img C)
    (h₅ : ∀ E : PieceSet (setting ρ W) → Pair, (∀ C, i ∉ C.1 → E C = (N C).2) → ∀ S : SignerSet (setting ρ W), i ∈ S.1 →
      (setting ρ W).check i S.1 (shareOf E i S)) :
    ∃ a, Live.val g (load P i (root :: (others i).map κ ++ .replicate n 0)) = some a := by
  have s₀ : (root :: (others i).map κ ++ .replicate n 0).getD 0 0 = root := rfl
  have s₁ := fun j hj => secret_pair i j hj root κ (.replicate n 0)
  have s₂ := secret_seed i root κ n
  generalize root :: (others i).map κ ++ .replicate n 0 = sec at s₀ s₁ s₂
  simp only [load, val_bind, val_H, val_expand, Option.bind_some, val_test, val_idAt, if_true, val_all, val_pure, s₂]
  rw [val_mapM g (held i) _ N fun C _ => h₃ C]
  have own (C) (h : i ∉ C.1) : (((held i).map N)[(held i).idxOf C]?.map (·.2)).getD 0 = (N C).2 := by rw [map_idx (mem_held.2 h)]; rfl
  refine ⟨_, step ⟨s₀ ▸ h₁, fun n => (n trivial).elim⟩ (step (fun j hj => if_pos ?_) (step (fun C hC => ?_) (step (h₅ _ own) rfl)))⟩
  · have ne := mem_others.1 hj
    rw [if_pos ⟨trivial, ne⟩, s₁ j hj]; exact h₂ j ne
  · rw [own C (mem_held.1 hC)]; exact h₄ C (mem_held.1 hC)
theorem val_four (w : WorksIn g) (t : 1 ≤ ρ.t ∧ ρ.t ≤ ρ.n) (hl : dealtBy i = []) (em run rs vw₂ vw₃ rho sid)
    (e₃ : Party (setting ρ W) → ThirdEntry (setting ρ W)) (ps got) (im : PieceSet (setting ρ W) → Vec 6 Fq) (N : PieceSet (setting ρ W) → Fin 64 × Pair)
    (h₁ : ∀ j, (e₃ j).images = if dealtBy j = [] then none else some (Prod.fst (g (.h (.image vw₂ j 0))),
      List.zipWith Wide.xor ((dealtBy j).map fun C => Wide.of (im C)) (List.ofFn (Prod.snd (g (.h (.image vw₂ j 0)))))))
    (h₂ : (e₃ i).rootId = idAt g (Prod.fst (g (.h (.rootKey (g (.h (.dealDraw rs .root))))))) sid i i)
    (h₃ : ∀ j ≠ i, (e₃ (min i j)).pairIds[(above (min i j)).idxOf (max i j)]? = some (idAt g (g (.h (.pairKey (ps j)))) sid i j))
    (hg : ∀ j k, List.getD (got j) k 0 = 0) (h₄ : ∀ C, Live.val g (piece 0 sid C) = some (N C))
    (h₅ : ∀ C, i ∉ C.1 → Common.image (g (.a rho)) (N C).2 = im C)
    (h₆ : ∀ E : PieceSet (setting ρ W) → Pair, (∀ C, i ∉ C.1 → E C = (N C).2) → ∀ S : SignerSet (setting ρ W), i ∈ S.1 →
      (setting ρ W).check i S.1 (shareOf E i S)) :
    let pub : Public (setting ρ W) := ⟨rho, sid, fun j => ((e₃ j).rootId, (e₃ j).pairIds, (e₃ j).sessionKey), im⟩
    let e (j : Party (setting ρ W)) : Option Seed := if dealtBy j = [] then none else some 0
    let vw₄ := viewAt g vw₃ 4 fun j => .four (e j)
    ∃ b s, (Prod.fst b).length = 32 * secretLength i ∧
      W.identity.verify (W.identity.gen (g (.h (.identity seed)))).1 (context "certify") (B.bytes (g (.h (.certify
        (g (.h (.group (g (.h (.description p))) vw₄ (g (.h (.publicValues pub)))))) (number i) b)))) s ∧
      Live.val g (Model.round ⟨false, em⟩ p seed i (.four run rs vw₂ vw₃ rho sid e₃ ps got none) (.four e)) =
        some (.certification vw₄ pub (b, s), none) := by
  intro pub e vw₄
  have h₀ (j) : e j = if dealtBy j = [] then none else some 0 := rfl
  clear_value e
  let pads (j : Party (setting ρ W)) : List Wide := if dealtBy j = [] then [] else List.ofFn (Prod.snd (g (.h (.image vw₂ j 0))))
  have img (C : PieceSet (setting ρ W)) : (do
      let j ← dealer C; let k := (dealtBy j).idxOf C
      Wide.read (Wide.xor (← (← (e₃ j).images).2[k]?) (← (← ((parties (setting ρ W)).map pads)[j.val]?)[k]?))) = some (im C) := by
    obtain ⟨j, hj⟩ := lead_some (G := setting ρ W) t.1 t.2 C
    have m := mem_led hj
    have l := List.idxOf_lt_length_of_mem m
    have q : ((parties (setting ρ W)).map pads)[j.val]? = some (pads j) := by rw [List.getElem?_map]; simp [parties]
    simp only [hj, Option.bind_eq_bind, Option.bind_some, q]
    simp [h₁, List.ne_nil_of_mem m, pads, l]
  let gid : Dig := g (.h (.group (g (.h (.description p))) vw₄ (g (.h (.publicValues pub)))))
  let l : List Key := g (.h (.dealDraw rs .root)) :: (others i).map (fun j => g (.h (.pairKey (ps j)))) ++ .replicate (held i).length 0
  have len : (flat l).length = 32 * secretLength i := by
    rw [flat_length]; simp only [l, secretLength, List.cons_append, List.length_cons, List.length_append, List.length_map,
      List.length_replicate, length_others, if_true]; omega
  have le : (flat l).length ≤ 32 * (setting ρ W).width := len ▸ Nat.mul_le_mul_left _ (secret_le _)
  let mac : Dig := g (.h (.mac seed gid (number i) (flat l)))
  let b : Box := (xorBytes (flat l) (B.bytes (g (.h (.box seed mac)))), mac)
  obtain ⟨s, e₁, e₂⟩ := sign_some g seed w "certify" (g (.h (.certify gid (number i) b))) run vw₄ (said_certify ..)
  obtain ⟨a, ld⟩ := val_load g pub _ (fun j => g (.h (.pairKey (ps j)))) (held i).length N h₂.symm h₃ h₄ h₅ h₆
  refine ⟨b, s, (xorBytes_length (m := 32 * (setting ρ W).width) le _).trans len, e₂, ?_⟩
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
  have ne : j ≠ i := fun e => List.ne_nil_of_mem (mem_led hj) (e ▸ hl)
  simp only [hj, if_neg ne, val_pure, hg]
end Rime.Witness.Controls.Tight
