import Rime.Proof.OpenForm.Spec
import Rime.Witness.Live.KeyEval
import Rime.Witness.Live.KeyWorld
import Rime.Witness.Live.SignBase
open Rime.Open Rime.OpenForm.Blame
noncomputable section
namespace Rime.Witness.OpenForm
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open
open Rime.Live (zeroStr samp_zeroStr dvWidth toyKem zeroAns fine widths)

section
variable {Z α β ι : Type} {V : Z → Type} (g : (z : Z) → V z)
theorem fx_bind (p : Prog Z V α) (f : α → Prog Z V β) : fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) :=
  Live.fixed_bind g p f
theorem fx_pure (a : α) : fixed g (pure a : Prog Z V α) = PMF.pure a := rfl
theorem fx_map (f : α → β) (p : Prog Z V α) : fixed g (f <$> p) = (fixed g p).map f := Live.fixed_bind g p _
theorem fx_sample (p : PMF α) : fixed g (sample p : Prog Z V α) = p := PMF.bind_pure p
theorem fx_each : ∀ (n : ℕ) (f : Fin n → Prog Z V α) (v : Fin n → α), (∀ i, fixed g (f i) = PMF.pure (v i)) →
    fixed g (each n f) = PMF.pure v
  | 0, _, _, _ => congrArg PMF.pure (funext fun i => i.elim0)
  | n + 1, f, v, h => by
    simp only [each, fx_bind, h 0, PMF.pure_bind, fx_each n (fun i => f i.succ) (fun i => v i.succ) fun i => h _, fx_pure]
    congr 1; exact Fin.cons_self_tail v
theorem fx_mapM (f : ι → Prog Z V α) (v : ι → α) : ∀ l : List ι, (∀ i ∈ l, fixed g (f i) = PMF.pure (v i)) →
    fixed g (l.mapM f) = PMF.pure (l.map v)
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.mapM_cons, fx_bind, h a (by simp), PMF.pure_bind, fx_mapM f v l fun i hi => h i (by simp [hi]), fx_pure,
      List.map_cons]
theorem fx_steer (hash : Bytes → Prog Z V Out) (hf : ∀ y, fixed g (hash y) = PMF.pure fine) (A t hidden mu W) :
    ∃ x, fixed g (steer hash A t hidden mu W) = PMF.pure (some ⟨x, take 48 fine, sampleInBall fine⟩) := by
  obtain ⟨j, hj⟩ := Live.choose_fine hidden t (cells A hidden W)
  refine ⟨mu ++ w1Encode ((cells A hidden W).w1 j), ?_⟩
  simp only [steer, fx_bind]
  rw [fx_each g 8 _ (fun _ => take 48 fine) fun i => by rw [fx_map, hf, PMF.pure_map], PMF.pure_bind,
    fx_each g 8 _ (fun _ => sampleInBall fine) fun i => by rw [fx_map, hf, PMF.pure_map], PMF.pure_bind, fx_pure, hj]
  rfl
theorem fx_digest (hash : Bytes → Prog Z V Out) (hf : ∀ y, fixed g (hash y) = PMF.pure fine) (k m) :
    fixed g (digest hash k m) = PMF.pure (take 64 fine) := by
  simp only [digest, fx_bind, hf, PMF.pure_bind, fx_pure]
end

abbrev P0 : Place := .printed 210000000 4547400000 8840000 6 14404000 45753
abbrev two : Line := ⟨2, 2, .gauss 14689 557, 9, 20765, 36, -40888982674, [P0]⟩
theorem two_mem : two ∈ lines := List.mem_cons_self
theorem place_two (i : Fin 2) (S) : placeOf two i S = P0 := by
  unfold placeOf Line.place; generalize #_ = j; cases j <;> rfl
theorem P0_mem : P0 ∈ Live.places := List.mem_cons_self
abbrev scheme (ok : Bool) : Scheme where
  VK := Key
  SK := Key
  Sig := Key × Bytes × Bytes
  gen k := (k, k)
  sign sk c m _ := some (sk, c, if ok then m else [])
  verify vk c m s := decide (s = (vk, c, m))
def j0 : Fin 13 := live 9 0 0
def ones {n : ℕ} : B n := fun _ => 255
def toyF (tw : Bool) : Prf := fun _ p c lab =>
  if p = 7 then zeroStr ((14689, 256), 557, 256) (Fin.ofNat _ c)
  else if p = 2 then zeroStr ((32 * 210000000, 1), 210000000, 1) (Fin.ofNat _ c)
  else if p = 9 then zeroStr dvWidth (Fin.ofNat _ c) else if p = 5 then (if c = j0.val then 0 else ones)
  else if p = 8 then fun _ => if tw then 0 else lab 2 else 0
abbrev world (ok tw : Bool) : World 2 := ⟨∅, 0, scheme ok, toyKem, toyF tw, 0, 0, 0, 0, 0⟩
variable {ok tw : Bool}
abbrev G (ok tw : Bool) := setting two (world ok tw)
def tag (a b c : Fin 256) : Dig := fun i => if i = 0 then a else if i = 1 then b else c
@[simp] theorem tag0 (a b c) : tag a b c 0 = a := rfl
@[simp] theorem tag1 (a b c) : tag a b c 1 = b := rfl
@[simp] theorem tag2 (a b c) : tag a b c 2 = c := rfl
theorem tag_inj {a b c a' b' c'} : tag a b c = tag a' b' c' ↔ a = a' ∧ b = b' ∧ c = c' :=
  ⟨fun h => ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩, fun ⟨h, h', h''⟩ => by rw [h, h', h'']⟩
def bit (sealed : Fin 9 → Wrap 2) : Fin 256 := if sealed = 0 then 0 else 1
def flo (e : Fin 256) : B 8 := if e = 0 then 0 else ones
def upOf (k : Fin 13) : B 8 := if k = j0 then 0 else ones
def sess : (x : Open.Point two (world ok tw)) → x.Ans
  | .offer _ _ f => tag 1 0 (f 0)
  | .ns _ _ k x => (tag 2 (.ofNat _ k) (x 0), 0, 0)
  | .cs _ _ k x => (tag 3 (.ofNat _ k) (x 0), upOf k)
  | .handle l => tag 4 0 ((l 0).1 2)
  | .cm _ _ _ sd => (tag 8 0 (sd 0), 0)
  | .ct _ _ _ _ _ sealed => tag 9 0 (bit sealed)
  | .floor ct .. => flo (ct 2)
  | .tau .. => 0
  | .nonce .. => 0
def keygen : (x : Point (G ok tw)) → x.Ans
  | .publicValues _ => tag 5 0 0
  | .group _ V _ => tag 6 0 (V 0)
  | x => zeroAns x
def low : (z : Ora (signer two (world ok tw))) → z.Ans | .h x => keygen x | .a _ => 0 | .s x => sess x | .f _ => fine
def echoOf : Req two (world ok tw) → Dig
  | .offer => tag 7 0 0 | .commit .. => tag 7 1 0 | .reveal _ _ _ sealed .. => tag 7 2 (bit sealed) | .sign .. => tag 7 3 0
def τ (ok tw : Bool) : (z : OpenForm.Blame.Point two (world ok tw)) → Answer two (world ok tw) z | .inl z => low z | .inr x => echoOf x.2.1
def tab : (x : Ask (G ok tw) (Open.Point two (world ok tw))) → x.Reply Open.Point.Ans
  | .h x => sess x | .f _ => fine | .own u => (toyF tw).use 0 u | .pair _ u => (toyF tw).use 0 u
theorem fx_up {α : Type} (p : X (signer two (world ok tw)) α) : fixed (τ ok tw) (up p) = fixed low p :=
  Live.Sign.fixed_via _ (fun _ => rfl) p
theorem fx_held {α : Type} (a : Held (G ok tw)) (p : Open.Z two (world ok tw) α) :
    fixed low (p.via (a.answer (T := signer two (world ok tw)))) = fixed tab p :=
  Live.Sign.fixed_via _ (fun x => by
    have h : ∀ K u, (toyF tw).use K u = (toyF tw).use 0 u := fun K u => by cases u <;> rfl
    rcases x with x | y | u | ⟨j, u⟩
    exacts [rfl, rfl, congrArg PMF.pure (h _ u), congrArg PMF.pure (h _ u)]) p

def grp (v : Fin 256) : Group (G ok tw) := ⟨tag 6 0 v, 0, 0, 0, fun _ => some 0⟩
def shr (ks : Key) : Share (G ok tw) := ⟨0, ks, fun _ => 0⟩
def byte (tw : Bool) (f : Seed) : Fin 256 := if tw then 0 else f 0
def listOf (a : Fin 256) : Digests two := fun k => (tag 2 (.ofNat _ k) a, tag 3 (.ofNat _ k) a)
def cellOf (a : Fin 256) (k : Fin 13) : (Dig × Key × Dig) × Dig × B 8 :=
  ((tag 2 (.ofNat _ k) a, 0, 0), tag 3 (.ofNat _ k) a, upOf k)
def vals (a : Fin 256) : Values two :=
  ⟨0, fun _ => (fun _ => a, fun _ => a), cellOf a, fun _ => some 0, some 0, 0, tag 8 0 0, 0⟩
theorem fx_H (x : Open.Point two (world ok tw)) : fixed (α := no_index x.Ans) tab (Open.H x) = PMF.pure (sess x) := rfl
theorem fx_own (u : Use) : fixed (α := no_index u.Ans) (tab (ok := ok) (tw := tw)) (own u) = PMF.pure ((toyF tw).use 0 u) := rfl
theorem fx_fips (y) : fixed (tab (ok := ok) (tw := tw)) (fips y) = PMF.pure fine := rfl
theorem nonce_zero (x) : nonceOf (ℓ := two) (W := world ok tw) P0 x = some 0 := by
  have : (toyF tw).use x.1 (.nonce x.2) = zeroStr ((32 * 210000000, 1), 210000000, 1) := by funext i; simp [Prf.use, toyF]
  rw [nonceOf]; erw [this]; exact samp_zeroStr ((32 * 210000000, 1), 210000000, 1) (by simp [widths])
theorem dv_zero (lab) : gaussianSample (2 ^ 32 - 16, 1) (2 ^ 28, 1) ((toyF tw).use 0 (.dither lab)) = some 0 := by
  have : (toyF tw).use 0 (.dither lab) = zeroStr dvWidth := by funext i; simp [Prf.use, toyF]
  rw [this]; exact samp_zeroStr dvWidth (by simp [widths, dvWidth])
variable (v : Fin 256) (ks : Key)
theorem fx_seeds (f) : fixed tab (seeds (grp (ok := ok) (tw := tw) v) (shr ks) f) =
    PMF.pure fun _ => (fun _ => byte tw f, fun _ => byte tw f) := by
  simp only [seeds, fx_bind, fx_H, fx_own, PMF.pure_bind, fx_pure]; rfl
theorem fx_opened (a : Fin 256) : fixed tab (opened (grp (ok := ok) (tw := tw) v) (shr ks) fun _ => (fun _ => a, fun _ => a)) =
    PMF.pure (cellOf a) := fx_each _ _ _ _ fun _ => rfl
theorem fx_offer : fixed tab (offer (grp (ok := ok) (tw := tw) v) (shr ks)) =
    (unif Seed).map fun f => (f, tag 4 0 (byte tw f)) := by
  simp only [offer, fx_bind, fx_sample, fx_seeds, fx_opened, fx_H, PMF.pure_bind, fx_pure]
  exact PMF.bind_pure_comp _ _
theorem fx_values (k : Token two (world ok tw)) : fixed tab (values (grp v) (shr ks) k) = PMF.pure (vals (byte tw k.f)) := by
  simp only [values, fx_bind, fx_seeds, fx_opened, fx_H, fx_own, PMF.pure_bind]
  rw [fx_each _ _ _ (fun _ => 0) fun _ => rfl]
  simp only [PMF.pure_bind, fx_pure, dv_zero, place_two, nonce_zero]
  rfl
end Rime.Witness.OpenForm
