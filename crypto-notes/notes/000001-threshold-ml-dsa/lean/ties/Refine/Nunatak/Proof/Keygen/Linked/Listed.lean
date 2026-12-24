import Refine.Nunatak.Statement.KeygenLinked
import Refine.Nunatak.Proof.Keygen.Bind.Listed
import Refine.Nunatak.Proof.Keygen.Game.Returns
/-! # The calls of Listed in the games are the calls behind them -/
noncomputable section
namespace Refine.Nunatak.Keygen.Linked
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol
open _root_.Nunatak.Engine.Keygen
open Game (Tables value rustRoles isRoles_rust)

theorem value_some {α : Type} {r : Result α} {a} : value r = some a ↔ r = ok a := by
  unfold value
  split <;> rename_i h
  · exact ⟨fun e => Option.some.inj e ▸ h.choose_spec, fun e => congrArg some (ok_injective (h.choose_spec.symm.trans e))⟩
  · exact ⟨nofun, fun e => absurd ⟨a, e⟩ h⟩
theorem rounded_eq [nunatak.Ext] (keys : Identity) (x z) : rounded keys x z = value (nunatak.keygen.Keygen.round x z) := by
  unfold rounded
  split
  swap; · rfl
  cases e : value (nunatak.keygen.Keygen.round x z) with
  | some r =>
    rw [value_some.2 (listed_round ⟨x, keys⟩ z r (value_some.1 e))]
    rcases r with ⟨_, _⟩ | _
    exacts [if_pos rfl, rfl]
  | none =>
    cases e' : value (nunatak.keygen.Listed.round ⟨x, keys⟩ z) with
    | none => rfl
    | some y =>
      obtain ⟨r, er, -⟩ := bind_inv (value_some.1 e')
      cases e.symm.trans (value_some.2 er)
theorem opened_new (X : nunatak.Ext) {keys : Identity} (short : ∀ p, (identityKeys keys p).length < 2 ^ 30) (i : Party) (ρ : Roles) :
    (((value (@nunatak.keygen.Listed.new (opening X (ownInput (bytes drawn.val) (roleByte ρ) i (identityKeys keys)))
      ⟨BitVec.ofNat _ i⟩ (rustRoles ρ) keys drawn lasting 0#u64)).join).bind fun y => if y.keys = keys then some y.state else none) =
      (value (@nunatak.keygen.Keygen.new X ⟨BitVec.ofNat _ i⟩ (rustRoles ρ) Game.zeros 0#u64)).join := by
  generalize hx : ownInput (bytes drawn.val) (roleByte ρ) i (identityKeys keys) = x
  have hi := Game.party_val i
  generalize (⟨BitVec.ofNat _ i⟩ : Usize) = j at hi ⊢
  obtain ⟨v, ev, hv⟩ := spec_imp_exists (valid_roles (rustRoles ρ))
  obtain rfl := hv.2 ⟨ρ, isRoles_rust ρ⟩
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (byte_spec (isRoles_rust ρ))
  obtain ⟨m, em, hm⟩ := spec_imp_exists (@own_seed_of (opening X x) keys short
    (fun k d => if k = bytes lasting.val ∧ d = x then List.replicate 32 0 ++ List.replicate 32 3 else List.replicate 64 3)
    (fun _ _ => (spec_ok _).2 (by split <;> rfl)) b j drawn lasting)
  rw [if_pos ⟨rfl, by rw [hb, hi]; exact hx⟩] at hm
  obtain rfl : m = Game.zeros := Std.Array.ext _ _ (bytes_injective (hm.trans rfl))
  obtain ⟨w, ew, -⟩ := spec_imp_exists (array_zeroize_spec
    (nunatak.zeroize.Zeroize.Blanket nunatak.U8.Insts.ZeroizeDefaultIsZeroes) Game.zeros)
  obtain ⟨a, ea, rfl⟩ := spec_imp_exists (copy_of_spec keys)
  have same : @nunatak.keygen.Keygen.new (opening X x) = @nunatak.keygen.Keygen.new X := rfl
  unfold nunatak.keygen.Listed.new
  rw [ev, bind_tc_ok, if_pos rfl, eb, bind_tc_ok, em, bind_tc_ok, same]
  cases e : value (@nunatak.keygen.Keygen.new X j (rustRoles ρ) Game.zeros 0#u64) with
  | some r =>
    rw [value_some.1 e, bind_tc_ok, ew, bind_tc_ok]
    rcases r with _ | x
    · exact congrArg (fun o => (Option.join o).bind _) (value_some.2 rfl)
    · dsimp only
      rw [ea, bind_tc_ok, value_some.2 rfl]; exact if_pos rfl
  | none =>
    generalize hy : value _ = y
    cases y with
    | none => rfl
    | some y =>
      obtain ⟨r, er, -⟩ := bind_inv (value_some.1 hy)
      cases e.symm.trans (value_some.2 er)
/-- On short keys, a start on the public call is the start of the game on advance. -/
theorem start_eq {B : Hashes} {Yb : Type} (C : Outside B) (T : Tables B) (F) (c : Party) {keys : Identity}
    (short : ∀ p, (identityKeys keys p).length < 2 ^ 30) (ρ : Roles) :
    start C T keys ρ = Game.host (Yb := Yb) C.toOutside T F c (.start ρ) ⟨[], false⟩ := by
  simp only [start, opened_new _ short, Game.host, List.nil_append, Bool.false_or]
theorem host_start {B : Hashes} {Yb : Type} (C : Outside B) (T : Tables B) (F) (c : Party) {keys : Identity}
    (short : ∀ p, (identityKeys keys p).length < 2 ^ 30) (ρ : Roles) (w) : host (Yb := Yb) c C T F keys (.start ρ) w =
      (fun r => ((), ⟨w.runs ++ r.2.runs.map (⟨·, fun _ => none⟩), w.broke || r.2.broke⟩)) <$>
        Game.host C.toOutside T F c (.start ρ) ⟨[], false⟩ := by
  rw [host, start_eq C T F c short]

end Refine.Nunatak.Keygen.Linked
