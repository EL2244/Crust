import Rime.Mldsa87.Proof.Game.KeyBase
import Rime.Mldsa87.Witness.GameControls.SeizeBase
import Rime.Mldsa87.Witness.GameControls.RunStatement
import Rime.Proof.Core.Wit.Base
open Rime.Mldsa87.MaskedForm.Model Shared.Games.Lifted.OneH.Live
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Witness.Controls
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Live hiding Fair Flat Keyed Sound Sure Toy Width accept_zero bit_ofBits check_zero cross_zero energy_zero fine fineBall fine_admissible fine_ball fine_energy fine_small fine_weight hide_ones hide_zero hide_zeros image_zero lead_some length_others mem_above mem_below mem_led mem_others mem_parts ofBits recovered samp_of samp_when samp_zero samp_zeroStr scale_zero scaled_zero secret_le secret_pos sent_le shareOf_zero started toyF toyH toyTable toyTable_support toyWorld use_id use_piece val val_H val_all val_bind val_discard val_expand val_failure val_ite val_keyId val_map val_mapM val_mapM' val_mapM_none val_need val_piece val_pure val_test val_test_some value_zero vec_zero wide_of_zero wide_one wide_read_zero wide_xor_self wide_xor_zero widths zeroAns zeroBits zeroStr zero_wide_xor zero₁ zero₂ zero₃ zero₄ zero₅ zero₆ zero₇
open Rime.Mldsa87.Live hiding Claims Fair Keyed Sound Wins recovered started
open Rime.Mldsa87.MaskedForm.Live
open Shared.Games.Lifted.OneH.Live (Path)
open Shared.Games.Roster.Core.Wit (path_iff)
attribute [local irreducible] keyCheck gaussianSample
variable {ρ : Row} {W : World ρ.n} (g : (z : Ora (signer ρ W)) → z.Ans) (x : Tests) (p : Description (setting ρ W)) (seed : Key)
  {i : Party (setting ρ W)}
theorem path_sure {Z α : Type} {V : Z → Type} {g : (z : Z) → V z} {q : Prog Z V α} (h : NoDraw q) {a} (e : Lifted.OneH.Live.Path g q a) : a = ev g q := by
  rw [path_iff, fixed_of_noDraw g h] at e; exact (PMF.mem_support_pure_iff _ _).1 e
def firstAt (i : Party (setting ρ W)) (nonce : Key) (rs : Dig) : FirstEntry := ⟨nonce, g (.h (.coin (g (.h (.description p))) i (g (.h (.dealDraw rs .coin))))), []⟩
theorem path_round1 (ha : above i = []) {o} (h : Lifted.OneH.Live.Path g (round1 p seed i).run o) : ∃ run rs nonce,
    o = some (.one (firstAt g p i nonce rs), .one run rs (firstAt g p i nonce rs)) := by
  unfold round1 at h; rw [ha] at h
  obtain ⟨r, -, h⟩ := h
  exact ⟨_, _, _, Eq.symm h⟩
/-- The primitives work at the values of the table. -/
structure WorksIn : Prop extends Exact W, Rime.Mldsa87.Recorded.WorksOn (T := signer ρ W) fun z v => g z = v
theorem Works.fits (w : Works W) : WorksIn g := ⟨⟨w.sound, w.valid, w.spare⟩, ⟨fun _ _ _ _ _ _ _ => w.signs .., fun _ _ _ _ => w.opens ..⟩⟩
def Said (c : String) (m : Dig) : Prop := (c = "round" ∨ c = "certify") ∧ Rime.Mldsa87.Recorded.Digest (T := signer ρ W) (fun z v => g z = v) m
theorem said_round (V k j e) : Said g "round" (g (.h (.round V k j e))) := ⟨.inl rfl, .inr (.inl ⟨_, _, _, _, rfl⟩)⟩
theorem said_certify (gid j b) : Said g "certify" (g (.h (.certify gid j b))) := ⟨.inr rfl, .inr (.inr ⟨_, _, _, rfl⟩)⟩
theorem WorksIn.zero {g : (z : Ora (signer ρ W)) → z.Ans} (w : WorksIn g) {σ V d} (e : g (.h (.draw σ V .kem)) = d) :
    W.kem.dec (W.kem.gen d).2 (W.kem.enc (W.kem.gen d).1 0).1 = (W.kem.enc (W.kem.gen d).1 0).2 := w.opens d 0 (.inr ⟨_, _, e⟩) (.inl rfl)
theorem sign_some (w : WorksIn g) (c m σ V) (h : Said g c m) : ∃ s, Live.val g (Model.identitySign seed c m (g (.h (.draw σ V .sig)))) = some s ∧
    W.identity.verify (W.identity.gen (g (.h (.identity seed)))).1 (context c) m.bytes s := by
  obtain ⟨s, e⟩ := Option.isSome_iff_exists.1 (w.signs (g (.h (.identity seed))) c m _ h.1 h.2 (.inr (.inl ⟨σ, V, rfl⟩)))
  exact ⟨s, (Key.val_sign g seed c m _).trans e, w.sound _ _ _ _ _ e⟩
theorem val_one (w : WorksIn g) (run rs mine) (e : Party (setting ρ W) → FirstEntry) (h₁ : e i = mine) (h₂ : ∀ j, (e j).deals.length = (above j).length)
    (h₃ : ∀ j, ∀ k ∈ above j, Mldsa87.sent j k = [] → (e j).deal j k = some (g (.h (.dealDigest (g (.h (.description p))) j k [])))) :
    let vw := viewAt g (g (.h (.description p))) 1 fun j => .one (e j)
    let m : SecondEntry (setting ρ W) := ⟨(W.kem.gen (g (.h (.draw run vw .kem)))).1, g (.h (.dealDraw rs .coin))⟩
    ∃ s, W.identity.verify (W.identity.gen (g (.h (.identity seed)))).1 (context "round") (B.bytes (g (.h (.round vw 2 (number i) (g (.h (.entry (.two m)))))))) s ∧
      Live.val g (Model.round x p seed i (.one run rs mine) (.one e)) = some (.two (m, s), some (.two run rs vw e (m, s))) := by
  intro vw m
  obtain ⟨s, e₁, e₂⟩ := sign_some g seed w "round" (g (.h (.round vw 2 (number i) (g (.h (.entry (.two m)))))))
    run vw (said_round ..)
  refine ⟨s, e₂, ?_⟩
  simp only [Model.round, val_bind, val_H, Option.bind_some, val_test, val_ite, val_all, val_viewAt, val_pure]
  rw [if_pos ⟨h₁, h₂⟩, Option.bind_some, e₁]
  split
  · rw [if_pos]; · rfl
    exact fun j _ => if_pos fun k hk => if_pos (h₃ j k (List.mem_of_mem_filter hk) (by simpa using (List.mem_filter.1 hk).2))
  · rfl
theorem val_two (ha : above i = []) (hl : dealtBy i = []) (run rs vw₁ e₁ mine) (e : Party (setting ρ W) → SecondEntry (setting ρ W) × W.identity.Sig) (h₁ : e i = mine)
    (h₂ : ∀ j, W.identity.verify (p.keys j) (context "round") (B.bytes (g (.h (.round vw₁ 2 (number j) (g (.h (.entry (.two (e j).1)))))))) (e j).2)
    (h₃ : ∀ j, W.kem.valid (e j).1.ek) (h₄ : ∀ j, g (.h (.coin (g (.h (.description p))) j (e j).1.coin)) = (e₁ j).coin) :
    let vw := viewAt g vw₁ 2 fun j => .two (e j).1; let r : Key × Dig := g (.h (.rho vw₁ fun j => (e j).1.coin))
    let m : ThirdEntry (setting ρ W) := ⟨[], idAt g (Prod.fst (g (.h (.rootKey (g (.h (.dealDraw rs .root))))))) r.2 i i, [], none, none⟩
    Live.val g (Model.round x p seed i (.two run rs vw₁ e₁ mine) (.two e)) =
      some (.three m [], some (.three run rs vw₁ vw e₁ r.1 r.2 (fun _ => 0) m)) := by
  simp only [Model.round, val_bind, val_H, Option.bind_some, val_test, val_all, val_viewAt, val_pure, ha, hl, h₁, h₂, h₃, h₄,
    if_true, implies_true, val_expand, List.mapM_nil, List.zip_nil_left, val_idAt]
  rfl
theorem val_three (hl : dealtBy i = []) (run rs vw₁ vw₂ e₁ rho sid upper mine) (e : Party (setting ρ W) → ThirdEntry (setting ρ W)) (parcel)
    (ps : Party (setting ρ W) → Dig) (y : Party (setting ρ W) → List Key) (h₁ : e i = mine)
    (h₂ : ∀ j, (e j).tags.length = (above j).length ∧ Mldsa87.Listed j (e j).pairIds (e j).sessionKey ∧
      (e j).images.map (·.2.length) = if dealtBy j = [] then none else some (dealtBy j).length)
    (h₃ : ∀ j < i, (Prod.snd (parcel j)).length = (Mldsa87.sent j i).length ∧
      g (.h (.pair (W.kem.dec (W.kem.gen (g (.h (.draw run vw₁ .kem)))).2 (parcel j).1) vw₂ (number j) (number i) (parcel j).1)) = ps j ∧
      (e j).tags[(above j).idxOf i]? = some (g (.h (.tag (ps j) (parcel j).2))) ∧ hide (parcel j).2 (g (.h (.pad (ps j)))) = y j ∧
      (FirstEntry.deal (e₁ j) j i) = some (g (.h (.dealDigest (g (.h (.description p))) j i (y j))))) :
    ∃ vw₃ give got, (∀ j < i, give j = g (.h (.give (ps j))) ∧ got j = y j) ∧
      Live.val g (Model.round x p seed i (.three run rs vw₁ vw₂ e₁ rho sid upper mine) (.three e parcel)) =
      some (.four none, some (.four run rs vw₂ vw₃ rho sid e give got none)) := by
  let φ (j) : List Key × Dig := (y j, g (.h (.give (ps j))))
  refine ⟨viewAt g vw₂ 3 fun j => .three (e j), fun j => (((below i).map φ)[j.val]?.map (·.2)).getD (upper j),
    fun j => (((below i).map φ)[j.val]?.map (·.1)).getD [], fun j hj => by simp [below_get hj, φ], ?_⟩
  simp only [Model.round, val_bind, val_H, Option.bind_some, val_test, val_viewAt, val_pure, hl, if_true]
  rw [if_pos ⟨h₁, fun j hj => (h₃ j (mem_below.1 hj)).1, h₂⟩, Option.bind_some, val_mapM g _ _ φ fun j hj => ?_]
  · rfl
  obtain ⟨-, a, b, c, d⟩ := h₃ j (mem_below.1 hj)
  simp only [val_bind, val_H, Option.bind_some, val_test, val_pure, a, b, d, if_true, φ]
  rw [← c, if_pos rfl]; rfl
end Rime.Mldsa87.MaskedForm.Witness.Controls
