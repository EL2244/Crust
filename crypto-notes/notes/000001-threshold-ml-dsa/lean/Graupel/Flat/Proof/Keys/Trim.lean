import Graupel.Flat.Proof.Keys.Rows
/-! # The games read a block through its view alone -/
noncomputable section
namespace Graupel.Flat.Signer.Ahead
open Classical Function Common Common.Hop Graupel.Flat.Late
open Graupel.Proof.Sign (Caps)
open Graupel.Rejection (idealBlock)
open Graupel.Lock (each_bind each_pmf_map)
variable {Q' β σ : Type} {R : Q' → Type}

/-- One block for each view. -/
def canon (b : PlainBlock) : PlainBlock := invFun view (view b)
theorem view_canon (b) : view (canon b) = view b := invFun_eq ⟨b, rfl⟩
theorem nonce_canon (b k) : nonce (canon b) k = nonce b k := congrArg (·.1) (congrFun (view_canon b) k)
theorem test_canon (b k c s Γ) : rejectionTest (canon b) k c s Γ = rejectionTest b k c s Γ := by
  have e : exponentialNoise (canon b) k = exponentialNoise b k := congrArg (·.2.1) (congrFun (view_canon b) k)
  have m : maskBits (canon b) k = maskBits b k := congrArg (·.2.2) (congrFun (view_canon b) k)
  simp only [rejectionTest, nonce_canon, e, m]
theorem dither_canon (G x b gk) : dither G x (canon b) gk = dither G x b gk := by simp only [dither, nonce_canon]
/-- The data of an attempt on the chosen block, with no identifier and with the unlock key changed by u. -/
def trim (u : UnlockKey → UnlockKey) (d : Try) : Try := { d with id := 0, block := canon d.block, uk := u d.uk }
variable {g : (q : Q') → R q} {H H' : Bytes → Prog Q' R Out} (k : Holder) (u : UnlockKey → UnlockKey)
theorem picked_trim (d o) : picked k H (trim u d) o = picked k H d o := by simp only [picked, trim, Try.k, test_canon]
theorem telling_trim (h : ∀ y, fixed g (H y) = fixed g (H' y)) (d r) : fixed g (telling (repicked k H) (trim u d) r) =
    (fixed g (telling (repicked k H') d r)).map (Option.map fun y => (y.1, trim u y.2)) := by
  by_cases a : r.Names d.gk
  · have e : telling (repicked k H) (trim u d) r = pure (d.held.map fun h => (h.2.1.v, trim u { d with report := r })) := if_pos a
    rw [e, telling, if_pos a, fixed_pure, fixed_pure, PMF.pure_map, Option.map_map]; rfl
  · have e : telling (repicked k H) (trim u d) r = repicked k H (trim u { d with report := r }) := if_neg a
    rw [e, telling, if_neg a, repicked_congr h]
    simp only [repicked, fixed_bind, picked_trim, fixed_pure, PMF.map_bind, PMF.pure_map, Option.map_map]; rfl

/-! ## Two games between the ends of the step -/
/-- Both keys of an attempt. -/
def pairs : PMF (GateKey × UnlockKey) := gateKeys.bind fun gk => unlockKeys.map (gk, ·)
def bare : PMF PlainBlock := idealBlock.map canon
def tagged : PMF (PlainBlock × (Fin 7 → GateKey × UnlockKey)) := bare.bind fun b => (each 7 fun _ => pairs).map (b, ·)
def begin (x : Fix) (b : PlainBlock) (y : GateKey × UnlockKey) : Prog Inner Inner.Ans (Vec 6 Fq × Try) :=
  fixing k.toGiven x { τ := x.τ, block := b, gk := y.1, uk := y.2 }
variable (C : Caps)
def middle (D : PMF β) (fx : Fix → β → Prog Inner Inner.Ans (Vec 6 Fq × Try)) : InCode β Unit :=
  { lastless C k with more := fresh C fun _ => D, fixes x b _ := fx x b }
/-- The keys come with the block. -/
def one := middle k C tagged fun x b => begin k x b.1 (b.2 x.k)
/-- The keys are drawn at fix. -/
def two := middle k C bare fun x b => sample pairs >>= begin k x b
def strip (b : Named) : PlainBlock × (Fin 7 → GateKey × UnlockKey) :=
  (canon b.2.1, fun k => (gateKey b.2.1 k, unlockKey b.2.2 k))
theorem tagged_eq (s : Splice) (id) : tagged = (named id).map strip := by
  have e := congrArg (PMF.map fun y : _ × (Fin 7 → GateKey) × (Fin 7 → UnlockKey) =>
    (invFun view y.1, fun k => (y.2.1 k, y.2.2 k))) s
  simp only [PMF.map_comp, PMF.map_bind] at e
  rw [named, PMF.map_comp]
  refine Eq.trans ?_ e.symm
  simp only [tagged, bare, pairs, each_bind, each_pmf_map _ fun (i : Fin 7) (uk : UnlockKey) => (_, uk), PMF.bind_map, PMF.map_bind,
    PMF.map_comp]
  rfl
theorem lastless_eq (s : Splice) (g : (z : Inner) → z.Ans) (pub B) :
    value g (one k C) C pub B (.start, ()) = value g (lastless C k) C pub B (.start, ()) := by
  refine Lock.val_proj (fun t => (dress (fun _ => strip) (fun _ => trim id) t.1, id t.2)) (fun _ _ => rfl) (fun x t => ?_) B (.start, ())
  rcases x with z | x | x | ⟨τ, msg, W⟩ | ⟨τ, y⟩ | x
  · exact follows_ora (PMF.map_id _).symm
  · exact follows_more (fresh_map g C (tagged_eq s) id ..)
  · refine follows_fix fun b => ?_
    simp only [one, middle, begin, lastless, whole, real, fixing, strip, fixed_map, dither_canon, PMF.map_comp]; rfl
  · refine follows_opens (fun _ => rfl) fun d μ => ?_
    simp only [one, middle, lastless, whole, real, fixed_map, fixed_bind, picked_trim, PMF.map_comp]; rfl
  · exact follows_tell fun d => telling_trim k id (fun _ => rfl) d y
  · exact follows_close (fun _ => .rfl) fun d => (PMF.map_id _).symm

/-! ## Both keys are drawn at fix -/
theorem two_eq (g : (z : Inner) → z.Ans) (pub B) :
    value g (one k C) C pub B (.start, ()) = value g (two k C) C pub B (.start, ()) := by
  refine val_late_start (fun (t : Tries PlainBlock Try × Unit) G => (dress (tag G) (fun _ => id) t.1, id t.2))
    (fun t z μ => μ = pairs ∧ z.1 < t.1.blocks.length ∧ z ∉ t.1.used) (fun _ => True) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => trivial) (fun x ⟨t, s⟩ _ => ?_) B (.start, ()) trivial (fun _ => (0, 0)) fun _ _ h => by cases h.2.1
  have mv := moves (g := g) (two k C) C pub (t := t) x s
  rcases x with z | nb | x | ⟨τ, msg, W⟩ | ⟨τ, y⟩ | x
  · exact .still (fun _ => follows_ora (PMF.map_id _).symm) fun r m j μ w => by rwa [show r.2.1 = t from mv r m] at w
  · refine ⟨fun r => rows pairs t.blocks.length (r.2.1.blocks.length - t.blocks.length), .inl ⟨fun G => ?_, fun r m j μ w => ?_⟩⟩
    · have n : (dress (tag G) (fun _ => (id : Try → Try)) t).blocks.length = t.blocks.length := List.length_mapIdx
      simp only [Code.serve, one, two, middle, fixed_map, fixed_fresh, n]
      split_ifs
      · simp only [tagged, each_bind, each_pmf_map _ fun (i : Fin (nb + 1)) (y : Fin 7 → GateKey × UnlockKey) => (_, y),
          PMF.map_bind, PMF.bind_bind, PMF.bind_map, PMF.map_comp]
        refine congrArg _ (funext fun ids => congrArg _ (funext fun b => ?_))
        have e := congrArg (PMF.map fun l => ((some ids : Option (Fin 8 → Seed)),
          ({ dress (tag G) (fun _ => (id : Try → Try)) t with blocks := l } : Tries _ Try), s)) (draws_rows pairs t.blocks b G)
        simp only [PMF.map_comp] at e
        refine e.symm.trans ?_
        simp only [comp_def, after, List.length_append, List.length_ofFn, Nat.add_sub_cancel_left]
        rfl
      · simp only [PMF.pure_map, PMF.pure_bind, after, Nat.sub_self, rows, draws]
    · obtain ⟨l, e⟩ := mv r m
      obtain ⟨rfl, a, b⟩ := w
      simp only [e, grown, List.length_append] at a b ⊢
      by_cases z : j.1 < t.blocks.length
      · exact .inr ⟨lawOf_none fun y hy c => by have := ((mem_rows _).1 hy).1; rw [c] at this; omega, trivial, z, b⟩
      · exact .inl (lawOf_some ((mem_rows _).2 ⟨by dsimp only; omega, rfl⟩) fun ν hν => ((mem_rows _).1 hν).2)
  · by_cases a : ∃ b, Ready C x t b
    · obtain ⟨b, a⟩ := a
      refine .reads (x.no, x.k) pairs (fun y => fixed g ((middle k C bare fun x b => begin k x b y).serve C pub (.use (.fix x)) (t, s)))
        ⟨rfl, (List.getElem?_eq_some_iff.1 a.1).1, a.2.2.1⟩ ?_ (fun G => follows_fix fun b => (PMF.map_id _).symm) fun y r m j μ w => ?_
      · simp only [serve_ready _ C pub a, two, middle, fixed_map, fixed_bind, fixed_sample, PMF.map_bind]
      · rw [serve_ready _ C pub a] at m
        obtain ⟨v, -, rfl⟩ := mem_map m
        have := not_or.1 (mt List.mem_cons.2 w.2.2)
        exact ⟨⟨w.1, w.2.1, this.2⟩, this.1⟩
    · have a := not_exists.1 a
      refine .still (fun G => ?_) fun r m j μ w => ?_
      · simp only [serve_unready _ C pub a, serve_unready _ C pub (unready_dress C a), fixed_pure, PMF.pure_map]
      · rw [serve_unready _ C pub a] at m; rwa [mem_pure m] at w
  · exact .still (fun _ => follows_opens (fun _ => rfl) fun _ _ => (PMF.map_id _).symm) fun r m j μ w => by
      rwa [(mv r m).1, (mv r m).2.1] at w
  · refine .still (fun _ => follows_tell fun _ => ?_) fun r m j μ w => by rwa [(mv r m).1, (mv r m).2.1] at w
    exact (PMF.map_id _).symm.trans (congrArg (PMF.map · _) (funext fun | none => rfl | some _ => rfl))
  · exact .still (fun _ => follows_close (fun _ => .rfl) fun _ => (PMF.map_id _).symm) fun r m j μ w => by
      rwa [(mv r m).1, (mv r m).2.1] at w
end Graupel.Flat.Signer.Ahead
