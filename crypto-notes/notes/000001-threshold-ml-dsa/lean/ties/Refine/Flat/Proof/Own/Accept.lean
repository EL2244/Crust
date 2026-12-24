import Refine.Flat.Proof.Own.Ends
import Refine.Flat.Proof.Own.Pins
import Refine.Flat.Proof.Model.Check
import Refine.Aggregate.Proof.Calls.Main
/-! # The model accepts exactly if the listing passes -/
noncomputable section
namespace Refine.Flat.Code
open Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Reader Refine.Aggregate Refine.Flat
open Aggregate.Flat (Suite Table Digested digestedOf digestWords withDigest afterKnown kind addr)
open Aggregate.Outer (keyCell)

theorem accepts_keyed {St : Type} (Z : Aggregate.Outer.Check Srt St) (G : Refine.Aggregate.In → Val) (x : St) (π : Z.Pf)
    (p : Val → Calls (Option Tx)) (hp : ∀ u, Z.rest x π u = (· ≠ none) <$> Aggregate.Outer.prog (p u)) :
    Accepts G ((Z.keyed cv).verify x π) ↔ (p (G (none, .keys (Z.list x)))).on
      (fun c => G (keyCell (cv (G (none, Z.name x π (G (none, .keys (Z.list x)))))) c)) ≠ none := by
  have e : Accepts G ((Z.keyed cv).verify x π) ↔ Common.Leaves id (((Z.rest x π (G (none, .keys (Z.list x)))).via
      fun c => Common.call (keyCell (cv (G (none, Z.name x π (G (none, .keys (Z.list x)))))) c)).via
      fun c => (pure (G c) : Aggregate.Closed Val)) := Iff.rfl
  rw [e, hp, Common.via_map, Common.via_map, leaves_map']
  exact leaves_prog (fun a => a ≠ none) G _ (fun c => Common.via_call _ _) _

theorem run_iff (Z : Suite) {b : Cls} {y} (hy : Z.systems.lookup b.val = some y) (front slots known proof g) :
    (Z.run b front slots known proof).on g ≠ none ↔ Rounds.Starts (bitsOf Z y) proof ∧
      ((afterKnown (front y) (Z.steps y) (Z.grinds y) (kind y) ((slots + 2 ^ (y.1 - 6) - 1) / 2 ^ (y.1 - 6)) (bitsOf Z y)).on g
        (startAt b (bitsOf Z y) known proof)).isSome := by
  rw [Suite.run, hy, Option.elim_some]
  dsimp only
  split
  · rename_i h
    rw [Calls.on_bind, and_iff_right (show Rounds.Starts (bitsOf Z y) proof from h)]
    show Option.map _ (Act.on _ g (startAt b (bitsOf Z y) known proof)) ≠ none ↔ _
    rw [Option.ne_none_iff_isSome, Option.isSome_map]; rfl
  · rename_i h
    exact iff_of_false (fun c => c rfl) fun c => h c.1

variable (dig : Bool) (M : Table) (x : Aggregate.Flat.Shown) (y : ℕ × ℕ × List Lv)
/-- The data of the rounds, with a digest or without. -/
def dataFor : Digested := digestedOf M (x.toClaim.data y) (roundedOf dig #x.signers) (fun j => x.key (x.index j)) x.ct
/-- The byte of the system, and the key of rounds and trees. -/
def clsFor : Cls := .ofNat _ (byteOf dig x.small #x.signers)
@[inherit_doc clsFor]
def keyFor (G : Refine.Aggregate.In → Val) : Fin 8 → Word := cv (G (none, .round (clsFor dig x) 0 0 (cut (x.known (G (none, .keys x.words))))))
theorem clsFor_val : (clsFor dig x).val = byteOf dig x.small #x.signers :=
  Nat.mod_eq_of_lt (by have := x.small.toNat_le; unfold byteOf; split_ifs <;> omega)

theorem plain_steps : Aggregate.Flat.plain.steps y = (dataFor false M x y).toPub.steps := rfl
theorem plain_grinds : Aggregate.Flat.plain.grinds y = (dataFor false M x y).toPub.grinds := rfl
theorem digest_steps : (withDigest M).steps y = (dataFor true M x y).steps := rfl
theorem digest_grinds : (withDigest M).grinds y = (dataFor true M x y).grinds := rfl
theorem digest_bits : bitsOf (suiteOf true) y = bitsOf (withDigest M) y := by
  have : (suiteOf true).grinds = (withDigest M).grinds := by rw [suiteOf, if_pos rfl]; dsimp only [withDigest]
  rw [bitsOf, bitsOf, this]
theorem digest_systems : (suiteOf true).systems = (withDigest M).systems := by rw [suiteOf, if_pos rfl]; dsimp only [withDigest]

variable {dig x y}
theorem accepts_iff_passes (G : Refine.Aggregate.In → Val) (proof : List Word) {g : Cell Srt → Val}
    (hg : Alike g fun c => G (keyCell (keyFor dig x G) c)) (hy : (suiteOf dig).systems.lookup (byteOf dig x.small #x.signers) = some y)
    (hs : slotsOf dig #x.signers ≤ 2 ^ y.1) (hx : x.Sized) (hd : dig → Set.InjOn (fun i => addr (x.key i)) x.signers)
    (hc : ¬ dig → x.ct = []) :
    (if dig then Accepts G ((Aggregate.Flat.digestCore.keyed cv).verify (M, x) proof)
      else Accepts G ((Aggregate.Flat.core.keyed cv).verify x.toClaim proof)) ↔
      (dig → x.ct.length = digestWords x.rounded) ∧ proof.length ≤ mostWords y ∧ Rounds.Starts (bitsOf (suiteOf dig) y) proof ∧
      (checkOne g dig (dataFor dig M x y) y.2.2 ((slotsOf dig #x.signers + 2 ^ (y.1 - 6) - 1) / 2 ^ (y.1 - 6))
        (bitsOf (suiteOf dig) y)).Passes (startAt (clsFor dig x) (bitsOf (suiteOf dig) y) (x.known (G (none, .keys x.words))) proof) := by
  have h1 : 1 ≤ #x.signers := card_pos.2 hx.2.1
  have hz := system_sizes hy
  rw [← clsFor_val] at hy
  cases dig
  · have hk : ∀ u, x.known u = x.toClaim.known u := fun u => by rw [Aggregate.Flat.Shown.known, hc nofun, List.append_nil]
    have ok : (dataFor false M x y).toPub.Ok := ⟨hz.1, h1, hs⟩
    have hy : Aggregate.Flat.plain.systems.lookup x.toClaim.byte.val = some y := hy
    rw [if_neg nofun]
    refine (accepts_keyed Aggregate.Flat.core G x.toClaim proof (Aggregate.Flat.verify x.toClaim proof) fun _ => rfl).trans ?_
    rw [Aggregate.Flat.verify, if_pos hx, checkOne_plain (y := y) (h := ok) (hr := rfl) (hy := rfl),
      afterKnown_blind _ _ _ _ _ _ _ _ hg, and_iff_right nofun, keyFor, hk, ← plain_steps M x y, ← plain_grinds M x y]
    refine (and_iff_right_of_imp (plain_length hy hs)).symm.trans (and_congr_right fun _ => ?_)
    exact run_iff Aggregate.Flat.plain hy _ _ _ _ _
  · have ok : (dataFor true M x y).Ok := ⟨hz.2.1 rfl, h1, hs⟩
    have hy : (withDigest M).systems.lookup x.byte.val = some y := digest_systems M ▸ hy
    rw [if_pos rfl]
    refine (accepts_keyed Aggregate.Flat.digestCore G (M, x) proof (x.verify M proof) fun _ => rfl).trans ?_
    rw [Aggregate.Flat.Shown.verify, checkOne_digest (y := y) (h := ok) (hy := rfl), afterKnown_blind _ _ _ _ _ _ _ _ hg, keyFor,
      ← digest_steps M x y, ← digest_grinds M x y, digest_bits M, show clsFor true x = x.byte from rfl,
      show slotsOf true #x.signers = x.slots from rfl, show dataFor true M x y = x.data M y from rfl]
    split
    · rename_i h0
      rw [and_iff_right fun _ => h0.2.2]
      refine (and_iff_right_of_imp (digest_length M hy hs)).symm.trans (and_congr_right fun _ => ?_)
      exact run_iff (withDigest M) hy _ _ _ _ _
    · rename_i h0
      exact iff_of_false (fun c => c rfl) fun c => h0 ⟨hx, hd rfl, c.1 rfl⟩

instance (cols mu : ℕ) (lvs : List Lv) : Decidable (InRange cols mu lvs) := by unfold InRange; infer_instance
theorem ranges_all : ∀ dig : Bool, ∀ x ∈ (suiteOf dig).systems, ∀ cols < 65, 1 ≤ cols → InRange cols (x.2.1 + 13) x.2.2.2 := by
  decide +kernel
theorem system_range {b : ℕ} (h : (suiteOf dig).systems.lookup b = some y) {slots : ℕ} (h1 : 1 ≤ slots) (hs : slots ≤ 2 ^ y.1) :
    InRange ((slots + 2 ^ (y.1 - 6) - 1) / 2 ^ (y.1 - 6)) (y.1 + 13) y.2.2 := by
  have hz := (system_sizes h).1
  obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 h
  refine ranges_all dig (b, y) (by rw [e]; simp) _ ?_ ?_ <;>
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hz <;>
    rcases hz with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at hs ⊢ <;> omega

end Refine.Flat.Code
