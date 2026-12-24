import SpongeEnd.Held
import SpongeEnd.WideAsk
import Sponge.BinKit
import Small.LiftOn
import MoulinBinary.Wide
import MoulinBinary.Lift
/-! The statements for a binary as it is written down, from checks that the kernel evaluates. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
open KCode.Ora (asks asking)

/-- No call of kem_sha. -/
def noSha : Stmt → Bool
  | .seq a b | .ite _ a b => noSha a && noSha b
  | .for _ _ _ b => noSha b
  | .call g b .. => g.name != "kem_sha" && noSha b
  | _ => true
theorem asks_id {c : Stmt} (h : noSha c = true) : asks c = c := by
  induction c with
  | seq a b iha ihb => simp only [noSha, Bool.and_eq_true] at h; rw [asks, iha h.1, ihb h.2]
  | ite c a b iha ihb => simp only [noSha, Bool.and_eq_true] at h; rw [asks, iha h.1, ihb h.2]
  | «for» i lo hi b ih => rw [asks, ih h]
  | call g b res x args arrs ih => simp only [noSha, Bool.and_eq_true, bne_iff_ne] at h; rw [asks, if_neg h.1, ih h.2]
  | _ => rfl
/-- The part that reads the source only. -/
def Source.fullOk (S : Source) : Bool :=
  (S.E.lookup ks).isNone && (S.H.lookup ks).isNone && (S.L.lookup ka).isNone && S.E.all (fun x => (S.H.lookup x.1).isNone) &&
  (List.range 4).all (fun k => (S.H.lookup k).isNone) &&
  (S.E ++ S.L).all (fun x => (S.H.lookup x.1).isSome || x.1 == ks || x.2.body.direct.all fun q => (S.H.lookup (key q.head.name)).isNone) &&
  S.L.all fun x => !lanedM.contains x.1 || noSha x.2.body
/-- The part that reads the data of the binary only. -/
def Data.fullOk (D : Data) : Bool :=
  (D.hook k3).isNone && (D.tbl k3).isNone && (D.hook ka).isNone && (D.tbl ka).isNone && (D.gap.lookup ka).isNone && (D.gap.lookup ks).isSome &&
  [Dom.shake128, .shake256].all (fun d => (D.hook (key (hasher d 2).head.name)).any fun x => x.2 == (d, 2)) &&
  (D.shaFn fun _ => none).any (fun q => (D.tbl ks).any fun i => ranked D.tbl5 i q) &&
  (D.askFn fun _ => none).any (ranked D.tbl5 ⟨0, 192, 1, 0, false⟩)
section
variable {C C' : Cfg} {V : Proc → Option (Fn × (Dyn → Processor.K Unit))} {g : Nat}
theorem own_sha (hv : V KCode.Ora.kem_sha = none) (hg : C.gap.lookup (key KCode.Ora.kem_sha.head.name) = some g) :
    some (Wide.own C V KCode.Ora.kem_sha).1 = (lowFn C false KCode.Ora.kem_sha).map (·.1) := by
  unfold Wide.own Wide.pack Wide.made lowFn frameOf
  rw [hv, hg]
  kernel_rfl
theorem own_ask (hv : V KCode.Ora.kem_ask = none) (hg : C.gap.lookup (key KCode.Ora.kem_ask.head.name) = some g) :
    some (Wide.own C V KCode.Ora.kem_ask).1 = (lowFn C false KCode.Ora.kem_ask).map (·.1) := by
  unfold Wide.own Wide.pack Wide.made lowFn frameOf
  rw [hv, hg]
  kernel_rfl
theorem own_old (hv : V KCode.kem_sha = none) (hg : C.gap.lookup (key KCode.kem_sha.head.name) = some g)
    (hg' : C'.gap.lookup (key KCode.kem_sha.head.name) = some g) :
    some (Wide.own C V KCode.kem_sha).1 = (lowFn C' false KCode.kem_sha).map (·.1) := by
  unfold Wide.own Wide.pack Wide.made lowFn frameOf
  rw [hv, hg, hg']
  kernel_rfl
end
variable {D : Data} {S : Source}
theorem lanes_none {p : Proc} (h : lanedM.contains (key p.head.name) = false) : ((D.cfg fun _ => none).lanes lanedM).vec p = none := by
  simp only [Cfg.lanes, h, Bool.false_eq_true, if_false]
theorem gap5 {f : Nat} (h : f ≠ ka) : (D.gap ++ [(ka, 16)]).lookup f = D.gap.lookup f := by
  simp only [List.lookup_append, List.lookup_cons, beq_false_of_ne h, List.lookup_nil, Option.or_none]
theorem lowFn_vec {vec vec'} {p : Proc} (h : p.body.Shas) : (lowFn (D.cfg vec) true p).map (·.1) = (lowFn (D.cfg vec') true p).map (·.1) := by
  have hC : (D.cfg vec).both = (D.cfg vec').both ∧ (D.cfg vec).tab = (D.cfg vec').tab := ⟨rfl, rfl⟩
  simp only [lowFn, Option.bind_eq_bind, Option.map_bind, Function.comp_def, lowE_5 hC]
  exact congrArg _ (funext fun _ => map_bind_eq ((code_asks ⟨rfl, rfl⟩ h ..).symm.trans (code_asks hC h ..)) fun _ _ _ => rfl)
section
variable (hS : S.Ok) (look : S.L.lookup ks = some KCode.kem_sha) (h : S.fullOk = true)
include hS look h
theorem wide5_asks {C' : Cfg} (hC : D.both = C'.both ∧ (D.cfg fun _ => none).tab = C'.tab) {x} (hx : x ∈ S.L)
    (g : (D.gap ++ [(ka, 16)]).lookup x.1 = C'.gap.lookup x.1) : (D.wide5 ⟨x.2.head, asks x.2.body, x.2.res⟩).map (·.1) =
      some (Wide.own C' ((D.cfg fun _ => none).lanes lanedM).vec x.2).1 := by
  have k : x.1 = key x.2.head.name := hS.keys x (by simp [hx])
  refine congrArg some (Wide.own_asks (C := (D.cfg5 fun _ => none).bare) hC
    (shas_of hS look fun q m => (hS.calls x (List.mem_append_right _ hx) q m).2) (k ▸ g) ?_)
  have z := List.all_eq_true.1 (Bool.and_eq_true_iff.1 h).2 x hx
  rw [Bool.or_eq_true, Bool.not_eq_true', k] at z
  rcases z with z | z
  · rw [lanes_none (p := x.2) z]; exact lanes_none z
  · rw [asks_id z]
attribute [local irreducible] Wide.own in
theorem fn_wide5 (f : Nat) : D.fn D.wide5 S f = D.fn D.wide S f := by
  unfold Data.fn Data.proc
  split
  · rename_i p e
    exact lowFn_vec (shas_of hS look fun q m => (hS.calls _ (List.mem_append_left _ (mem_of_lookup e)) q m).2)
  · cases e : S.L.lookup f with
    | none => rw [Option.bind_none, Option.bind_none]
    | some p =>
      have n : f ≠ ka := fun z => by
        simp only [Source.fullOk, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
        exact nomatch (z ▸ e).symm.trans h.1.1.1.1.2
      have m := mem_of_lookup e
      have w : fnOf (D.cfg D.wide5) p = fnOf (D.cfg D.wide) p :=
        (wide5_asks (D := D) (C' := (D.cfg5 fun _ => none).bare) hS look h ⟨rfl, rfl⟩ m rfl).symm.trans
          (wide5_asks (C' := (D.cfg fun _ => none).bare) hS look h ⟨rfl, rfl⟩ m (gap5 n))
      rw [Option.bind_some, Option.bind_some, w]
theorem Data.ok5 (hD : D.Ok D.wide S) : D.Ok D.wide5 S :=
  { hD with fns := fun x hx => ⟨by rw [Data.fnOk, fn_wide5 hS look h]; exact (hD.fns x hx).1, (hD.fns x hx).2⟩ }
theorem Data.fullOk_of (h' : D.fullOk = true) : D.FullOk D.wide5 S := by
  have h0 := h
  simp only [Source.fullOk, Data.fullOk, Bool.and_eq_true, Option.isNone_iff_eq_none, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    Option.any_eq_true, Bool.not_eq_true', List.mem_range, Option.isSome_iff_exists] at h h'
  obtain ⟨⟨⟨⟨⟨⟨a1, a2⟩, -⟩, a3⟩, a4⟩, a5⟩, -⟩ := h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩, g, b0⟩, b6⟩, q, b7, i, b8, b9⟩, b10⟩ := h'
  have g5 := (gap5 keys_ne.1.symm).trans b0
  have p1 : D.shaFn D.wide5 = D.shaFn fun _ => none := own_sha (lanes_none (by decide +kernel)) g5
  have p2 : D.askFn D.wide5 = D.askFn fun _ => none := own_ask (lanes_none (by decide +kernel)) (show (D.gap ++ [(ka, 16)]).lookup ka = some 16 by
    simp only [List.lookup_append, b5, Option.none_or, List.lookup_cons, beq_self_eq_true])
  refine ⟨⟨look, a1, a2⟩, ⟨b1, b2, b3, b4, b5⟩, fun d hd => ?_, a3, fun k hk => a4 k (by omega), fun x hx n m => ?_,
    ⟨p1, p2, own_old (lanes_none (by decide +kernel)) g5 b0⟩, fun x hx n => ?_, ⟨q, i, p1.trans b7, b8, b9⟩, p2 ▸ b10⟩
  · obtain ⟨⟨a, y⟩, c1, c2⟩ := b6 d hd
    cases c2; exact ⟨a, c1⟩
  · rcases a5 x hx with (⟨_, z⟩ | z) | z
    · rw [n] at z; cases z
    · exact absurd z m
    · exact z
  · rw [asking_other fun z => n (by rw [hS.keys x (by simp [hx]), z]; rfl)]
    exact wide5_asks (C' := (D.cfg5 fun _ => none).bare) hS look h0 ⟨rfl, rfl⟩ hx rfl
theorem held_on {ε : Type} {entries : List (String × Nat × Nat)} {code : ε → Proc} {bare : ε → Prop} {keeps k} (hD : D.Ok D.wide S)
    (h' : D.fullOk = true) (hK : D.Keyed S k ∧ ∀ x ∈ keeps, D.off x.2.part ≠ k) (entryInfos : S.E.all (fun x => D.keepOk keeps x.2) = true)
    (places : S.E.all (fun x => entries.lookup x.2.head.name == (D.keep keeps x.2.head).map fun g => (g.2.1, g.1.w + g.1.w')) = true)
    (he : ∀ e, code e ∈ S.E.map (·.2)) (ho : ∀ e, onStore true (code e).body = true) (hb : ∀ e, D.endsOk D.wide (code e) = true ∨ bare e)
    (hs : ∀ e, (code e).Sound5) (side : D.side entries = true) (V : Bridge.View) (hT : Bridge.Pair D.T V) :
    let B := written V.T D.parts D.stack D.hooks entries code
    Processor.InPlaceOn k B code bare (D.lift V fun e => D.shows5 keeps S k (code e)) ∧ Processor.PermutesIn k B code bare := by
  have m := entry_key hS he
  have d := D.ok5 hS look h hD
  have f := D.fullOk_of hS look h h'
  have b : BuiltOn D keeps D.wide5 S k (D.shaLeak S k) code bare := ⟨Wide.over_lowers (C := D.cfg5 fun _ => none)
    (lanes_sound (D.cfg fun _ => none) lanedM), hS, d, f, hK, sha_runs hS d f hK.1, m, fun e => ⟨List.all_eq_true.1 entryInfos _ (m e), ho e⟩,
    fun e => (hb e).imp_left fun z q w => by
      rw [fn_wide5 hS look h, Data.fn, (hS.entry _ (m e)).1] at w
      obtain ⟨x, a, rfl⟩ := Option.map_eq_some_iff.1 w
      rwa [Data.endsOk, a] at z⟩
  have e := D.written_eq places m (U := V.T)
  exact ⟨Bridge.Lift.inPlaceOn (D.fine side hT) (e ▸ b.carried), Bridge.Lift.permutesIn (D.fine side hT)
    (e ▸ holds_of (wide_lowers (D.cfg fun _ => none) lanedM) hS hD m (fun e => List.all_eq_true.1 entryInfos _ (m e)) ho hb) (e ▸ b.permutes hs)⟩
end
end Small
