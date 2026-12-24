import Rime.Mldsa87.Masked.Witness.Live.Toy
import Rime.Mldsa87.Witness.Game.Plan
import Rime.Mldsa87.Witness.Game.Toy
import Rime.Mldsa87.Witness.Live.KeySteps
open Rime.Mldsa87.MaskedForm.Model
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Witness
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Mldsa87.Live
open Rime.Mldsa87.MaskedForm.Live (rowToy rowToy_fit masked_given)
open Rime.Live (get_idx take_zero xor_zero xorBytes_one xor_zeros xor_ones b_one ones_ne flat_zero keys_zero getD_zero mapM_some mapM_ite ite_bind)
attribute [local irreducible] keyCheck gaussianSample
variable {ρ : Row} (C : Finset (Fin ρ.n)) (h : Fin ρ.n) (F : Prf)
abbrev Wt : World ρ.n := toyWorld ρ.n C h F
abbrev Gt : Setting := setting ρ (Wt C h F)
def p0 : Description (Gt C h F) := ⟨[], toySeed ρ.n⟩
def e1 (j : Party (Gt C h F)) : FirstEntry := ⟨0, 0, .replicate (above j).length 0⟩
def sig0 (j : Fin ρ.n) (c : String) : (Wt C h F).identity.Sig := (toySeed ρ.n j, context c, (0 : Dig).bytes)
def e2 (j : Party (Gt C h F)) : SecondEntry (Gt C h F) × (Wt C h F).identity.Sig := (⟨(), 0⟩, sig0 C h F j "round")
def e3 (j : Party (Gt C h F)) : ThirdEntry (Gt C h F) := ⟨.replicate (above j).length 0, 0, .replicate (above j).length 0, none,
  if dealtBy j = [] then none else some (0, .replicate (dealtBy j).length 1)⟩
def parcel0 (i j : Party (Gt C h F)) : Parcel (Gt C h F) := (0, .replicate (Mldsa87.sent j i).length 1)
def e4 (j : Party (Gt C h F)) : Option Seed := if dealtBy j = [] then none else some 1
def pub0 : Public (Gt C h F) := ⟨0, 0, fun j => (0, .replicate (above j).length 0, none), fun _ => 0⟩
def cert0 (j : Party (Gt C h F)) : Box × (Wt C h F).identity.Sig := ((.replicate (32 * secretLength j) 1, 0), sig0 C h F j "certify")
def rec0 : RecoveryData (Gt C h F) := ⟨0, pub0 C h F, cert0 C h F⟩
def group0 : Group (Gt C h F) := ⟨0, 0, 0, fun _ => 0, fun _ => none⟩
def held0 (i : Party (Gt C h F)) : Held (Gt C h F) := ⟨⟨i, 0, fun _ => 0⟩, 0, fun _ => 0⟩
def in1 (i : Party (Gt C h F)) : Run (Gt C h F) := .one 0 0 (e1 C h F i)
def in2 (i : Party (Gt C h F)) : Run (Gt C h F) := .two 0 0 0 (e1 C h F) (e2 C h F i)
def in3 (i : Party (Gt C h F)) : Run (Gt C h F) := .three 0 0 0 0 (e1 C h F) 0 0 (fun _ => 0) (e3 C h F i)
def got0 (i j : Party (Gt C h F)) : List Key := ((below i)[j.val]?.map fun a => .replicate (Mldsa87.sent a i).length 0).getD []
def in4 (i : Party (Gt C h F)) : Run (Gt C h F) := .four 0 0 0 0 0 0 (e3 C h F) (fun _ => 0) (got0 C h F i) (e4 C h F i)
def m3 (i : Party (Gt C h F)) : Model.Message ρ (Wt C h F) := .three (e3 C h F i) ((above i).map fun j => parcel0 C h F j i)
variable {C h F} {sess : (x : (signer ρ (Wt C h F)).P) → (signer ρ (Wt C h F)).A x} {fips : Bytes → Out} (x : Tests)
abbrev tab (sess : (x : (signer ρ (Wt C h F)).P) → (signer ρ (Wt C h F)).A x) (fips : Bytes → Out) : Table ρ (Wt C h F) :=
  toyTable (signer ρ (Wt C h F)) sess fips
theorem val_sign (s c m r) : Live.val (α := no_index _) (tab sess fips) (Model.identitySign s c m r) = some (s, context c, m.bytes) := by
  simp [Model.identitySign, toyTable, toyH]
theorem payload' (rs i j) : Live.val (tab sess fips) (dealSeeds rs i j) = some (.replicate (Mldsa87.sent i j).length 0) :=
  val_payload (y := rowToy ρ C h F) rs i j
theorem view' (V k es) : Live.val (tab sess fips) (view V k es) =
    some (if k = 2 ∧ ∃ j, toyH (.entry (es j)) = B.take 64 (2 : Key) then 1 else 0) := val_view (y := rowToy ρ C h F) V k es
theorem idx' {G : Setting} {i j : Party G} (l : j < i) : (List.replicate (above j).length (0 : Dig))[(above j).idxOf i]? = some 0 :=
  get_idx (mem_above.2 l) 0
theorem val_round1 (p s i) : Live.val (tab sess fips) (round1 p s i) = some (.one (e1 C h F i), in1 C h F i) := by
  have e : ∀ q : PMF Key, Live.val (tab sess fips) (OptionT.lift (sample q)) = some q.support_nonempty.some := fun _ => rfl
  simp [round1, e, val_mapM', payload', mapM_some, headD_zero, toyTable, toyH, zeroAns, e1, in1]
theorem val_one (i) : Live.val (tab sess fips) (Model.round x (p0 C h F) (toySeed ρ.n i) i (in1 C h F i) (.one (e1 C h F))) =
    some (.two (e2 C h F i), some (in2 C h F i)) := by
  simp +contextual [in1, Model.round, val_test, val_all, view', val_sign, toyTable, toyH, zeroAns, e1, FirstEntry.deal, in2, e2,
    sig0, mem_above, idx']
theorem val_three (i) : Live.val (tab sess fips) (Model.round x (p0 C h F) (toySeed ρ.n i) i (in3 C h F i)
    (.three (e3 C h F) (parcel0 C h F i))) = some (.four (e4 C h F i), some (in4 C h F i)) := by
  have h₁ : ∀ j, (e3 C h F j).tags = .replicate (above j).length 0 := fun _ => rfl
  simp only [in3, Model.round, Live.val_bind, val_H, val_test, view', val_mapM', Option.bind_some, ite_bind, val_pure]
  rw [if_pos ⟨trivial, fun j _ => by simp [parcel0], fun j => ⟨by simp [h₁], by simp [Listed, e3], by unfold e3; split <;> simp⟩⟩,
    mapM_eq _ _ (fun a => (.replicate (Mldsa87.sent a i).length 0, 0)) fun a ha => by
      simp [h₁, toyTable, toyH, zeroAns, parcel0, headD_one, idx' (mem_below.1 ha), hide_ones, sent_le, headD_zero, FirstEntry.deal, e1]]
  simp [toyTable, toyH, zeroAns, in4, e4, comp_def, map_const_getD]
  split <;> rfl
variable (hy : (rowToy ρ C h F).Fit)
include hy
theorem piece' (seed sid D) : Live.val (tab sess fips) (piece seed sid D) = some (0, 0) := val_piece (y := rowToy ρ C h F) _ hy ..
theorem keyId' (K sid i j) : Live.val (tab sess fips) (keyId K sid i j) = some 0 := val_keyId (y := rowToy ρ C h F) _ hy ..
theorem val_two (i) : Live.val (tab sess fips) (Model.round x (p0 C h F) (toySeed ρ.n i) i (in2 C h F i) (.two (e2 C h F))) =
    some (m3 C h F i, some (in3 C h F i)) := by
  simp [in2, Model.round, val_test, val_all, view', toyTable, toyH, zeroAns, e1, e2, sig0, p0, val_mapM', m3,
    payload', piece' hy, keyId' hy, mapM_some, hide_zeros, sent_le, headD_one, in3, e3, parcel0, comp_def,
    map_const_getD, two_ne, or_not, b_one, wide_one]
  split <;> rfl
theorem image' (D : PieceSet (Gt C h F)) : (do
    let j ← dealer D; let k := (dealtBy j).idxOf D
    Wide.read (Wide.xor (← (← (e3 C h F j).images).2[k]?)
      (← (← ((parties (Gt C h F)).map fun j => List.replicate (dealtBy j).length (1 : Wide))[j.val]?)[k]?))) = some (0 : Vec 8 Fq) := by
  obtain ⟨j, hj⟩ := lead_some (G := Gt C h F) hy.one hy.le D
  have := mem_led hj
  simp [hj, e3, List.ne_nil_of_mem this, parties, get_idx this]
theorem load' (i : Party (Gt C h F)) : Live.val (tab sess fips) (load (pub0 C h F) i (.replicate (secretLength i) 0)) = some (held0 C h F i) :=
  (val_load (y := rowToy ρ C h F) hy i (Live.pub0 _) _).trans ((if_pos ⟨ids_pub0 (y := rowToy ρ C h F) i, fun _ _ => rfl⟩).trans
    (congrArg some (held0_eq (y := rowToy ρ C h F) i _)))
omit hy in
theorem unbox' (s gid i) (x x' : Bytes) (m : Dig) (e : xorBytes x (1 : B (32 * (Gt C h F).width)).bytes = x') :
    Live.val (tab sess fips) (unbox s gid i (x, m)) = if (fun _ => x'.sum) = m then some x' else none :=
  val_unbox (y := rowToy ρ C h F) s gid i x x' m e
theorem val_four (i : Party (Gt C h F)) : Live.val (tab sess fips) (Model.round x (p0 C h F) (toySeed ρ.n i) i (in4 C h F i) (.four (e4 C h F))) =
    some (.certification 0 (pub0 C h F) (cert0 C h F i), none) := by
  simp only [in4, Model.round, Live.val_bind, val_H, val_test, view', val_mapM', Option.bind_some, ite_bind]
  rw [if_pos ⟨trivial, fun j => by unfold e4; split <;> simp [*]⟩,
    mapM_eq _ _ (fun j => .replicate (dealtBy j).length 1) fun j _ => by
      unfold e4 e3; split <;> simp [*, val_test, toyTable, toyH, b_one]]
  simp only [Option.bind_some, image' hy, Option.isSome_some, implies_true, if_true, Option.getD_some, val_ite, Live.val_bind,
    val_mapM', val_H, mapM_some, val_pure, toyTable, toyH, zeroAns, val_sign]
  have s : (0 : Key) :: ((others i).map fun _ => 0) ++ (held i).map (fun _ => 0) = .replicate (secretLength i) 0 :=
    secret0 (y := rowToy ρ C h F) i
  have l : 32 * secretLength i ≤ 32 * (Gt C h F).width := Nat.mul_le_mul_left _ (secret_le i)
  have g (j k) : (got0 C h F i j).getD k 0 = 0 := by unfold got0; cases (below i)[j.val]? <;> simp
  rw [mapM_eq (held i) _ (fun _ => 0) fun D _ => by
        obtain ⟨j, hj⟩ := lead_some (G := Gt C h F) hy.one hy.le D
        simp only [hj, val_ite, val_H, val_pure, g]; split <;> rfl,
      Option.bind_some, s, flat_zero, xor_zeros l, unbox' _ _ _ _ _ _ (xor_ones l), if_pos rfl,
      Option.bind_some, keys_zero, val_discard]
  erw [load' hy]
  simp [pub0, cert0, sig0, e3, secret_pos]; rfl
omit hy in
theorem check' : Live.val (tab sess fips) (check (p0 C h F) (rec0 C h F)) = some (group0 C h F) := val_check (y := rowToy ρ C h F)
theorem recover' (i) : Live.val (tab sess fips) (recover (p0 C h F) (toySeed ρ.n i) i (rec0 C h F)) =
    some (group0 C h F, held0 C h F i) := val_recover (y := rowToy ρ C h F) hy i
end Rime.Mldsa87.MaskedForm.Witness
