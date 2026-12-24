import Rime.BoundSessions.Witness.Base.Key
import Rime.BoundSessions.Witness.Plan
import Rime.BoundSessions.Witness.Sessions.Key
import Rime.Witness.Live.SampLift
namespace Rime.BoundSessions.Live
export Rime.Live (b_one e1 e2 e3 flat_zero got0 group0 headD_one headD_zero hide_ones hide_zeros ids_pub0 ite_bind keys_zero lead_some lift mapM_eq mapM_some map_const_getD mem_above mem_below p0 parcel0 pub0 rec0 rowToy cert0 secret0 secret_le secret_pos sent_le sig0 toySeed two_ne wide_one xor_ones xor_zeros)
end Rime.BoundSessions.Live
namespace Rime.BoundSessions.Model
export Rime.Model (Tests)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model

end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model.Wit
export Rime.Witness (Gt Wt e1 e2 e3 got0 group0 p0 parcel0 pub0 rec0 cert0 sig0)
end Rime.BoundSessions.Model.Wit
namespace Rime.BoundSessions.Model.Wit

end Rime.BoundSessions.Model.Wit
noncomputable section
namespace Rime.BoundSessions.Model.Wit
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Live
attribute [local irreducible] keyCheck gaussianSample
variable {ρ : Row} (C : Finset (Fin ρ.n)) (h : Fin ρ.n) (F : Prf)
export Rime.Witness (Wt Gt p0 e1 sig0 e2 e3 parcel0 pub0 cert0 rec0 group0 got0)
variable {C h F} {sess : (x : (signer ρ (Wt C h F)).P) → (signer ρ (Wt C h F)).A x} {fips : Bytes → Out} (x : Tests)
abbrev tab (sess : (x : (signer ρ (Wt C h F)).P) → (signer ρ (Wt C h F)).A x) (fips : Bytes → Out) : Table ρ (Wt C h F) :=
  toyTable (signer ρ (Wt C h F)) sess fips
theorem val_sign (s c m r) : Live.val (α := no_index _) (tab sess fips) (identitySign s c m r) = some (s, context c, m.bytes) := by
  simp [identitySign, toyTable, toyH]
theorem payload' (rs i j) : Live.val (tab sess fips) (dealSeeds rs i j) = some (.replicate (Rime.sent i j).length 0) :=
  val_payload (y := rowToy ρ C h F) rs i j
theorem view' (V k es) : Live.val (tab sess fips) (view V k es) =
    some (if k = 2 ∧ ∃ j, toyH (.entry (es j)) = B.take 64 (2 : Key) then 1 else 0) := val_view (y := rowToy ρ C h F) V k es
theorem val_round1 (p s i) : Live.val (tab sess fips) (round1 p s i) = some (.one (e1 C h F i), _root_.Rime.BoundSessions.Model.Wit.in1 C h F i) := by
  have e : ∀ q : PMF Key, Live.val (tab sess fips) (OptionT.lift (sample q)) = some q.support_nonempty.some := fun _ => rfl
  simp [round1, e, val_mapM', payload', mapM_some, headD_zero, toyTable, toyH, zeroAns, e1, _root_.Rime.BoundSessions.Model.Wit.in1]
theorem val_one (i) : Live.val (tab sess fips) (round x (p0 C h F) (toySeed ρ.n i) i (_root_.Rime.BoundSessions.Model.Wit.in1 C h F i) (.one (e1 C h F))) =
    some (.two (e2 C h F i), some (_root_.Rime.BoundSessions.Model.Wit.in2 C h F i)) := by
  simp +contextual [_root_.Rime.BoundSessions.Model.Wit.in1, round, val_test, val_all, view', val_sign, toyTable, toyH, zeroAns, e1, FirstEntry.deal, _root_.Rime.BoundSessions.Model.Wit.in2, e2,
    sig0, mem_above, idx']
theorem pair_zero {ι : Type} (o : Option ι) : (o.map fun _ => ((0 : Dig), (0 : Dig))).getD 0 = 0 := by cases o <;> rfl
theorem val_three (i) : Live.val (tab sess fips) (round x (p0 C h F) (toySeed ρ.n i) i (_root_.Rime.BoundSessions.Model.Wit.in3 C h F i)
    (.three (e3 C h F) (parcel0 C h F i))) = some (.four (four0 C h F i), some (_root_.Rime.BoundSessions.Model.Wit.in4 C h F i)) := by
  have h₁ : ∀ j, (e3 C h F j).tags = .replicate (above j).length 0 := fun _ => rfl
  simp only [_root_.Rime.BoundSessions.Model.Wit.in3, round, Live.val_bind, val_H, val_test, view', val_mapM', Option.bind_some, ite_bind, val_pure]
  rw [if_pos ⟨trivial, fun j _ => by simp [parcel0], fun j => ⟨by simp [h₁], by simp [Listed, e3], by unfold e3; split <;> simp⟩⟩,
    mapM_eq _ _ (fun a => (.replicate (Rime.sent a i).length 0, 0, 0)) fun a ha => by
      simp [h₁, toyTable, toyH, zeroAns, parcel0, headD_one, idx' (mem_below.1 ha), hide_ones, sent_le, headD_zero, FirstEntry.deal, e1]]
  simp [toyTable, toyH, zeroAns, _root_.Rime.BoundSessions.Model.Wit.in4, four0, Locks.entry, comp_def, map_const_getD, val_mapM', mapM_some, pair_zero, -List.map_const']
  split <;> rfl
variable (hy : (rowToy ρ C h F).Fit)
include hy
theorem piece' (seed sid D) : Live.val (tab sess fips) (piece seed sid D) = some (0, 0) := val_piece (y := rowToy ρ C h F) _ hy ..
theorem keyId' (K sid i j) : Live.val (tab sess fips) (keyId K sid i j) = some 0 := val_keyId (y := rowToy ρ C h F) _ hy ..
theorem val_two (i) : Live.val (tab sess fips) (round x (p0 C h F) (toySeed ρ.n i) i (_root_.Rime.BoundSessions.Model.Wit.in2 C h F i) (.two (e2 C h F))) =
    some (_root_.Rime.BoundSessions.Model.Wit.m3 C h F i, some (_root_.Rime.BoundSessions.Model.Wit.in3 C h F i)) := by
  simp [_root_.Rime.BoundSessions.Model.Wit.in2, round, val_test, val_all, view', toyTable, toyH, zeroAns, e1, e2, sig0, p0, val_mapM', _root_.Rime.BoundSessions.Model.Wit.m3,
    payload', piece' hy, keyId' hy, mapM_some, hide_zeros, sent_le, headD_one, _root_.Rime.BoundSessions.Model.Wit.in3, e3, parcel0, comp_def,
    map_const_getD, two_ne, or_not, b_one, wide_one, pair_zero]
  split <;> rfl
theorem load' (i : Party (Gt C h F)) : Live.val (tab sess fips) (load (pub0 C h F) i (.replicate (secretLength i) 0)) = some (_root_.Rime.BoundSessions.Model.Wit.held0 C h F i) :=
  (val_load (y := rowToy ρ C h F) hy i (Live.pub0 _) _).trans ((if_pos ⟨ids_pub0 (y := rowToy ρ C h F) i, fun _ _ => rfl⟩).trans
    (congrArg some (held0_eq (y := rowToy ρ C h F) i _)))
omit hy in
theorem unbox' (s gid i) (x x' : Bytes) (m : Dig) (e : xorBytes x (1 : B (32 * (Gt C h F).width)).bytes = x') :
    Live.val (tab sess fips) (unbox s gid i (x, m)) = if (fun _ => x'.sum) = m then some x' else none :=
  val_unbox (y := rowToy ρ C h F) s gid i x x' m e
theorem val_four (i : Party (Gt C h F)) : Live.val (tab sess fips) (round x (p0 C h F) (toySeed ρ.n i) i (_root_.Rime.BoundSessions.Model.Wit.in4 C h F i) (.four (four0 C h F))) =
    some (.certification 0 (pub0 C h F) (cert0 C h F i), none) := by
  simp only [_root_.Rime.BoundSessions.Model.Wit.in4, round, Live.val_bind, val_H, val_test, view', val_mapM', Option.bind_some, ite_bind]
  rw [if_pos ⟨trivial, fun j => Locks.entry_length ..⟩,
    mapM_eq _ _ (fun j => .replicate (dealtBy j).length 1) fun j _ => by
      rw [four0, Locks.opening_entry]; unfold e3; split <;> simp [*, val_test, toyTable, toyH, b_one]]
  simp only [Option.bind_some, image' hy, Option.isSome_some, implies_true, if_true, Option.getD_some, val_ite, Live.val_bind,
    val_mapM', val_H, mapM_some, val_pure, toyTable, toyH, zeroAns, val_sign]
  have s : (0 : Key) :: ((others i).map fun _ => 0) ++ (held i).map (fun _ => 0) = .replicate (secretLength i) 0 :=
    secret0 (y := rowToy ρ C h F) i
  have l : 32 * secretLength i ≤ 32 * (Gt C h F).width := Nat.mul_le_mul_left _ (secret_le i)
  have g (j k) : (got0 C h F i j).getD k 0 = 0 := by unfold got0; cases (Rime.below i)[j.val]? <;> simp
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
    some (group0 C h F, _root_.Rime.BoundSessions.Model.Wit.held0 C h F i) := val_recover (y := rowToy ρ C h F) hy i
end Rime.BoundSessions.Model.Wit
