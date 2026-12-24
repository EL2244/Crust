import Rime.BoundSessions.Proof.Game.KeyBase
import Rime.BoundSessions.Witness.Base.Controls.SeizeBase
import Rime.BoundSessions.Witness.Sessions.SureKeyBase
import Rime.BoundSessions.Witness.SureRunStatement
import Rime.Witness.Controls.SeizeCertify
open Common
namespace Rime.BoundSessions.Live
export Rime.Live (honest mem_above)
end Rime.BoundSessions.Live
namespace Rime.BoundSessions.Model

end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model
export Rime.Model (setting)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model.Controls
export Rime.Witness.Controls (map_idx step)
end Rime.BoundSessions.Model.Controls
namespace Rime.BoundSessions.Model.Honest
export Rime.Witness.Honest (Kind)
end Rime.BoundSessions.Model.Honest
namespace Rime.BoundSessions.Model.Honest.Rite

end Rime.BoundSessions.Model.Honest.Rite
namespace Rime.BoundSessions.Wide
export Rime.Wide (hidden of xor)
end Rime.BoundSessions.Wide
noncomputable section
namespace Rime.BoundSessions.Model.Honest
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Live Rime.BoundSessions.Model.Controls
attribute [local irreducible] keyCheck gaussianSample
/-- The primitives work at the values of the table. -/
structure Serves {ρ : Row} {W : World ρ.n} (g : (z : Ora (signer ρ W)) → z.Ans) : Prop extends Correct W,
  Rime.BoundSessions.Recorded.WorksOn (T := signer ρ W) fun z v => g z = v
theorem serves {ρ : Row} {W : World ρ.n} (w : Kind W) (g : (z : Ora (signer ρ W)) → z.Ans) : Serves g :=
  ⟨⟨w.sound, w.valid⟩, ⟨fun _ _ _ _ _ _ _ => w.signs .., fun _ _ _ _ => w.opens ..⟩⟩
structure Rite (ρ : Row) (W : World ρ.n) where
  (g : (z : Ora (signer ρ W)) → z.Ans) (p : Description (setting ρ W)) (seed r : Fin ρ.n → Key) (N : PieceSet (setting ρ W) → Fin 64 × Pair) (w : Serves g)
variable {ρ : Row} {W : World ρ.n}
namespace Rite
variable (d : Rite ρ W) (i j : Party (setting ρ W))
def pid : Dig := d.g (.h (.description d.p))
def run : Dig := d.g (.h (.run (d.seed i) d.pid (d.r i)))
def rs : Dig := d.g (.h (.draw (d.run i) d.pid .role))
def coin : Key := d.g (.h (.dealDraw (d.rs i) .coin))
def root : Key := d.g (.h (.dealDraw (d.rs i) .root))
def sp (C : PieceSet (setting ρ W)) : Key := d.g (.h (.dealDraw (d.rs i) (.seed C)))
def pay : List Key := (Rime.sent i j).map (d.sp i)
def sg (c : String) (m : Dig) (rnd : Key) : W.identity.Sig :=
  (W.identity.sign (W.identity.gen (d.g (.h (.identity (d.seed i))))).2 (context c) m.bytes rnd).getD
    (Option.get _ (d.w.signs 0 "round" 0 0 (.inl rfl) (.inl rfl) (.inl rfl)))
def e₁ : FirstEntry := ⟨d.g (.h (.draw (d.run i) d.pid .nonce)), d.g (.h (.coin d.pid i (d.coin i))),
  (above i).map fun j => d.g (.h (.dealDigest d.pid i j (d.pay i j)))⟩
def vw₁ : Dig := viewAt d.g d.pid 1 fun j => .one (d.e₁ j)
def kem : Dig := d.g (.h (.draw (d.run i) d.vw₁ .kem))
def m₂ : SecondEntry (setting ρ W) := ⟨(W.kem.gen (d.kem i)).1, d.coin i⟩
def e₂ : SecondEntry (setting ρ W) × W.identity.Sig := (d.m₂ i, d.sg i "round" (d.g (.h (.round d.vw₁ 2 (number i) (d.g (.h (.entry (.two (d.m₂ i))))))))
  (d.g (.h (.draw (d.run i) d.vw₁ .sig))))
def vw₂ : Dig := viewAt d.g d.vw₁ 2 fun j => .two (d.m₂ j)
def toss : Key × Dig := d.g (.h (.rho d.vw₁ d.coin))
def A : Mat := d.g (.a d.toss.1)
def enc : W.kem.CT × Key := W.kem.enc (d.m₂ j).ek (d.g (.h (.draw (d.run i) d.vw₂ (.m (number j) (d.m₂ j).ek))))
def ps : Dig := d.g (.h (.pair (d.enc i j).2 d.vw₂ (number i) (number j) (d.enc i j).1))
def hidden : List Key := hide (d.pay i j) (d.g (.h (.pad (d.ps i j))))
def give : Dig := d.g (.h (.give (d.ps i j)))
def out : Parcel (setting ρ W) × Dig × Dig × Dig :=
  (((d.enc i j).1, d.hidden i j), d.g (.h (.tag (d.ps i j) (d.hidden i j))), d.give i j, d.ps i j)
def op : Seed := d.g (.h (.dealDraw (d.rs i) (.opening d.vw₂)))
def cover : Dig × (Fin (dealtBy i).length → Wide) := d.g (.h (.image d.vw₂ i (d.op i)))
def own : Key × Key := d.g (.h (.rootKey (d.root i)))
def im (C : PieceSet (setting ρ W)) : Vec 6 Fq := Common.image d.A (d.N C).2
def e₃ : ThirdEntry (setting ρ W) := ⟨(above i).map fun j => (d.out i j).2.1, idAt d.g (d.own i).1 d.toss.2 i i,
  (above i).map fun j => idAt d.g (d.g (.h (.pairKey (d.give i j)))) d.toss.2 i j, none, if dealtBy i = [] then none else
    some ((d.cover i).1, List.zipWith Wide.xor ((dealtBy i).map fun C => Wide.of (d.im C)) (List.ofFn (d.cover i).2))⟩
def upper : Dig × Dig := (((above i).map (d.out i))[(above i).idxOf j]?.map (·.2.2)).getD 0
def a₁ : BoundSessions.Run (setting ρ W) := .one (d.run i) (d.rs i) (d.e₁ i)
def a₂ : BoundSessions.Run (setting ρ W) := .two (d.run i) (d.rs i) d.vw₁ d.e₁ (d.e₂ i)
def a₃ : BoundSessions.Run (setting ρ W) := .three (d.run i) (d.rs i) d.vw₁ d.vw₂ d.e₁ d.toss.1 d.toss.2 (d.upper i) (d.e₃ i)
def Listed : Prop := ∀ i, d.p.keys i = (W.identity.gen (d.g (.h (.identity (d.seed i))))).1
def Drawn : Prop := ∀ C j, dealer C = some j → Live.val d.g (piece (d.sp j C) d.toss.2 C) = some (d.N C)
theorem sg_eq {c m} (hc : c = "round" ∨ c = "certify") (hm : Rime.BoundSessions.Recorded.Digest (T := signer ρ W) (fun z v => d.g z = v) m) (σ V) :
    W.identity.sign (W.identity.gen (d.g (.h (.identity (d.seed i))))).2 (context c) m.bytes (d.g (.h (.draw σ V .sig))) =
      some (d.sg i c m (d.g (.h (.draw σ V .sig)))) := by
  obtain ⟨s, e⟩ := Option.isSome_iff_exists.1 (d.w.signs (d.g (.h (.identity (d.seed i)))) c m _ hc hm (.inr (.inl ⟨σ, V, rfl⟩)))
  rw [sg, e]; rfl
theorem val_round (V k j e σ V') : Live.val d.g (identitySign (d.seed i) "round" (d.g (.h (.round V k j e))) (d.g (.h (.draw σ V' .sig)))) =
    some (d.sg i "round" (d.g (.h (.round V k j e))) (d.g (.h (.draw σ V' .sig)))) :=
  (Key.val_sign d.g ..).trans (d.sg_eq i (.inl rfl) (.inr (.inl ⟨_, _, _, _, rfl⟩)) ..)
theorem val_certify (gid j b σ V) : Live.val d.g (identitySign (d.seed i) "certify" (d.g (.h (.certify gid j b))) (d.g (.h (.draw σ V .sig)))) =
    some (d.sg i "certify" (d.g (.h (.certify gid j b))) (d.g (.h (.draw σ V .sig)))) :=
  (Key.val_sign d.g ..).trans (d.sg_eq i (.inr rfl) (.inr (.inr ⟨_, _, _, rfl⟩)) ..)
theorem round_ok (l : d.Listed) (V k j e σ V') : W.identity.verify (d.p.keys i) (context "round") (B.bytes (d.g (.h (.round V k j e))))
    (d.sg i "round" (d.g (.h (.round V k j e))) (d.g (.h (.draw σ V' .sig)))) := by
  rw [l]; exact d.w.sound _ _ _ _ _ (d.sg_eq i (.inl rfl) (.inr (.inl ⟨_, _, _, _, rfl⟩)) ..)
theorem certify_ok (l : d.Listed) (gid j b σ V) : W.identity.verify (d.p.keys i) (context "certify") (B.bytes (d.g (.h (.certify gid j b))))
    (d.sg i "certify" (d.g (.h (.certify gid j b))) (d.g (.h (.draw σ V .sig)))) := by
  rw [l]; exact d.w.sound _ _ _ _ _ (d.sg_eq i (.inr rfl) (.inr (.inr ⟨_, _, _, rfl⟩)) ..)
theorem val_pay : Live.val d.g (dealSeeds (d.rs i) i j) = some (d.pay i j) := val_mapM _ _ _ _ fun _ _ => rfl
theorem deal_eq {j k : Party (setting ρ W)} (h : j < k) : (d.e₁ j).deal j k = some (d.g (.h (.dealDigest d.pid j k (d.pay j k)))) :=
  map_idx (mem_above.2 h) _
theorem val_one (x) : Live.val d.g (round x d.p (d.seed i) i (d.a₁ i) (.one d.e₁)) = some (.two (d.e₂ i), some (d.a₂ i)) := by
  simp only [a₁, round, val_bind, val_H, Option.bind_some, val_test, val_ite, val_all, val_viewAt, val_pure]
  rw [if_pos ⟨trivial, fun j => List.length_map _⟩, Option.bind_some, val_round, Option.bind_some]
  split
  · rw [if_pos]; · rfl
    refine fun j _ => if_pos fun k hk => if_pos ((d.deal_eq (mem_above.1 (List.mem_of_mem_filter hk))).trans ?_)
    rw [pay, (by simpa using (List.mem_filter.1 hk).2 : Rime.sent j k = [])]; rfl
  · rfl
theorem val_two (l : d.Listed) (n : d.Drawn) (e) : Live.val d.g (round ⟨false, e⟩ d.p (d.seed i) i (d.a₂ i) (.two d.e₂)) =
    some (.three (d.e₃ i) ((above i).map fun j => (d.out i j).1), some (d.a₃ i)) := by
  simp only [a₂, round, val_bind, val_H, Option.bind_some, val_test, val_all, val_viewAt, val_pure, if_true, val_expand, val_idAt]
  refine step (fun j _ => if_pos (d.round_ok j l ..)) (step (fun j => d.w.valid _) (step (fun j _ => if_pos rfl) ?_))
  rw [val_mapM d.g (dealtBy i) _ d.N fun C hC => by rw [val_bind, val_H]; exact n C i (lead_led hC), Option.bind_some,
    val_mapM d.g (above i) _ (d.out i) fun j _ => by
      simp only [val_bind, val_H, Option.bind_some, val_pay, val_test, Bool.false_eq_true, false_imp_iff, if_true, val_pure]; rfl,
    Option.bind_some, val_mapM d.g _ _ (fun y => idAt d.g (d.g (.h (.pairKey y.2.2.2.1))) d.toss.2 i y.1) fun _ _ => rfl, Option.bind_some]
  have z : ((above i).zip ((above i).map (d.out i))).map (fun y => idAt d.g (d.g (.h (.pairKey y.2.2.2.1))) d.toss.2 i y.1) =
      (above i).map fun j => idAt d.g (d.g (.h (.pairKey (d.give i j)))) d.toss.2 i j := by
    rw [List.zip_map_right, List.zip_eq_zipWith, List.zipWith_self, List.map_map, List.map_map]; rfl
  rw [z, a₃, e₃]
  by_cases h : dealtBy i = []
  · simp only [if_pos h, val_bind, val_pure, Option.bind_some, val_idAt, List.map_map]; rfl
  · simp only [if_neg h, val_bind, val_H, val_test, Bool.false_eq_true, false_imp_iff, if_true, val_pure, Option.bind_some, val_idAt,
      List.map_map]; rfl
end Rite
end Rime.BoundSessions.Model.Honest
