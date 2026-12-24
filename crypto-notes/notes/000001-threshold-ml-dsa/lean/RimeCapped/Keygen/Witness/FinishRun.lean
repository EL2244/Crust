import RimeCapped.Keygen.Witness.FinishBase
/-! # The values of an honest run -/
noncomputable section
namespace RimeCapped.Keygen.Finish
open Classical Finset Function Common Common.Hop Hops.Shell Hops.Shell.Four
/-- A table, a description, the seeds and the fresh bytes of one run. -/
structure Rite {ρ : Row} (S : Samplers ρ) (W : World ρ.T) (D : Draws ρ) where
  (g : (z : Ora (signer S W D)) → z.Ans) (p : Description (setting S W)) (seed r : Fin ρ.T → Key)
attribute [local irreducible] piece
variable {ρ : Row} {S : Samplers ρ} {W : World ρ.T} {D : Draws ρ} {α β ι : Type}
theorem step {c : Prop} {_ : Decidable c} {x y : Option α} (h : c) (e : x = y) : (if c then x else none) = y := (if_pos h).trans e
theorem mapM_of {l : List ι} {f : ι → Option α} (φ : ι → α) (h : ∀ a ∈ l, f a = some (φ a)) : l.mapM f = some (l.map φ) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, h a (by simp), ih fun b hb => h b (by simp [hb])]; rfl
theorem mem_above {G : Setting} {i j : Party G} : j ∈ above i ↔ i < j := by simp [above]
theorem mem_below {G : Setting} {i j : Party G} : j ∈ below i ↔ j < i := by simp [below]
theorem mem_others {G : Setting} {i j : Party G} : j ∈ others i ↔ j ≠ i := by simp [others]
theorem below_eq {G : Setting} (i j : Party G) : (below i)[j.val]? = if j < i then some j else none := by
  have e : below i = (List.finRange G.n).take i := by
    rw [below]; conv_lhs => rw [← List.take_append_drop i (List.finRange G.n)]
    rw [List.filter_append, List.filter_eq_self.2, List.filter_eq_nil_iff.2, List.append_nil]
    · intro a ha
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
      simp [Fin.lt_def]
    · intro a ha
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
      simp [Fin.lt_def] at hk ⊢; omega
  rw [e, List.getElem?_take]
  exact if_congr Iff.rfl (by rw [List.getElem?_eq_getElem (by simp)]; simp) rfl
theorem lead_led {G : Setting} {C : PieceSet G} {i} : C ∈ dealtBy i ↔ dealer C = some i := by simp [dealtBy, mem_parts]
theorem sent_nil {i j : Party (setting S W)} (h : j ≠ i) : sent i j = [] := List.filter_eq_nil_iff.2 fun C a b =>
  h (Option.some.inj ((lead_held (by simpa using b)).symm.trans (lead_led.1 a)))
namespace Rite
variable (d : Rite S W D) (i j : Party (setting S W))
def pid : Dig := d.g (.h (.description d.p))
def run : Dig := d.g (.h (.run (d.seed i) d.pid (d.r i)))
def rs : Dig := d.g (.h (.draw (d.run i) d.pid .role))
def coin : Key := d.g (.h (.dealDraw (d.rs i) .coin))
def root : Key := d.g (.h (.dealDraw (d.rs i) .root))
def sp (C : PieceSet (setting S W)) : Key := d.g (.h (.dealDraw (d.rs i) (.seed C)))
def e₁ : FirstEntry := ⟨d.g (.h (.draw (d.run i) d.pid .nonce)), d.g (.h (.coin d.pid i (d.coin i))),
  (above i).map fun j => d.g (.h (.dealDigest d.pid i j []))⟩
def vw₁ : Dig := viewOf d.g d.pid 1 fun j => .one (d.e₁ j)
def kem : Dig := d.g (.h (.draw (d.run i) d.vw₁ .kem))
def m₂ : SecondEntry (setting S W) := ⟨(W.kem.gen (d.kem i)).1, d.coin i⟩
def e₂ (s : Fin ρ.T → W.identity.Sig) : SecondEntry (setting S W) × W.identity.Sig := (d.m₂ i, s i)
def vw₂ : Dig := viewOf d.g d.vw₁ 2 fun j => .two (d.m₂ j)
def toss : Key × Dig := d.g (.h (.rho d.vw₁ d.coin))
def A : Mat := d.g (.a d.toss.1)
def seedOf (C : PieceSet (setting S W)) : Key := (dealer C).elim 0 (d.sp · C)
def N (C : PieceSet (setting S W)) : Tried (setting S W) × Pair := (eval d.g (piece (d.seedOf C) d.toss.2 C).run).getD ((0, []), 0)
def enc : W.kem.CT × Key := W.kem.enc (d.m₂ j).ek (d.g (.h (.draw (d.run i) d.vw₂ (.m (number j) (d.m₂ j).ek))))
def ps : Dig := d.g (.h (.pair (d.enc i j).2 d.vw₂ (number i) (number j) (d.enc i j).1))
def give : Dig := d.g (.h (.give (d.ps i j)))
def out : Parcel (setting S W) × Dig × Dig := (((d.enc i j).1, []), d.g (.h (.tag (d.ps i j) [])), d.give i j)
def op : Seed := d.g (.h (.dealDraw (d.rs i) (.opening d.vw₂)))
def cover : Dig × (Fin (dealtBy i).length → Wide) := d.g (.h (.image d.vw₂ i (d.op i)))
def own : Key × Key := d.g (.h (.rootKey (d.root i)))
def im (C : PieceSet (setting S W)) : Vec 6 Fq := (setting S W).image d.A (d.N C).2
def e₃ : ThirdEntry (setting S W) := ⟨(above i).map fun j => (d.out i j).2.1, idOf d.g (d.own i).1 d.toss.2 i i,
  (above i).map fun j => idOf d.g (d.g (.h (.pairKey (d.give i j)))) d.toss.2 i j, none, if dealtBy i = [] then none else
    some ((d.cover i).1, List.zipWith Wide.xor ((dealtBy i).map fun C => Wide.of (d.im C)) (List.ofFn (d.cover i).2))⟩
def upper : Dig := (((above i).map (d.out i))[(above i).idxOf j]?.map (·.2.2)).getD 0
def a₁ : Run (setting S W) := .one (d.run i) (d.rs i) (d.e₁ i)
def a₂ (s : Fin ρ.T → W.identity.Sig) : Run (setting S W) := .two (d.run i) (d.rs i) d.vw₁ d.e₁ (d.e₂ i s)
def a₃ : Run (setting S W) := .three (d.run i) (d.rs i) d.vw₁ d.vw₂ d.e₁ d.toss.1 d.toss.2 (d.upper i) (d.e₃ i)
def parcel : Parcel (setting S W) := ((above j).map fun k => (d.out j k).1)[(above j).idxOf i]?.getD ((W.kem.enc (d.m₂ j).ek 0).1, [])
def taken : List (List Key × Dig) := (below i).map fun j => ([], d.give j i)
def e₄ : Option Seed := if dealtBy i = [] then none else some (d.op i)
def vw₃ : Dig := viewOf d.g d.vw₂ 3 fun j => .three (d.e₃ j)
def kept : Dig := ((d.taken i)[j.val]?.map (·.2)).getD (d.upper i j)
def got : List Key := ((d.taken i)[j.val]?.map (·.1)).getD []
def a₄ : Run (setting S W) := .four (d.run i) (d.rs i) d.vw₂ d.vw₃ d.toss.1 d.toss.2 d.e₃ (d.kept i) (d.got i) (d.e₄ i)
def entry : Dig × Key := (d.g (.h (.round d.vw₁ 2 (number i) (d.g (.h (.entry (.two (d.m₂ i))))))), d.g (.h (.draw (d.run i) d.vw₁ .sig)))
/-- The signatures s are those that the parties make on m, and they verify under the keys of the description. -/
def Signed (c : String) (m : Fin ρ.T → Dig × Key) (s : Fin ρ.T → W.identity.Sig) : Prop := ∀ i,
  sigOf d.g (d.seed i) c (m i).1 (m i).2 = some (s i) ∧ W.identity.verify (d.p.keys i) (context c) (m i).1.bytes (s i)
theorem signed (k : ∀ i, d.p.keys i = (W.identity.gen (d.g (.h (.identity (d.seed i))))).1) (c) (m : Fin ρ.T → Dig × Key)
    (w : ∀ i, Signs (setting S W) (d.g (.h (.identity (d.seed i)))) c (m i).1 (m i).2) : ∃ s, d.Signed c m s := by
  choose s a b using w
  exact ⟨s, fun i => ⟨by rw [sigOf, show (setting S W).W.identity.sign _ _ _ _ = _ from a i]; exact if_pos (by simpa using b i), k i ▸ b i⟩⟩
theorem deal_eq {j k : Party (setting S W)} (h : j < k) : (d.e₁ j).deal j k = some (d.g (.h (.dealDigest d.pid j k []))) := map_at _ (mem_above.2 h)
theorem shaped : (d.e₃ j).tags.length = (above j).length ∧ Listed j (d.e₃ j).pairIds (d.e₃ j).sessionKey ∧
    (d.e₃ j).images.map (·.2.length) = if dealtBy j = [] then none else some (dealtBy j).length := by
  refine ⟨List.length_map _, ⟨List.length_map _, by simp [e₃]⟩, ?_⟩
  unfold e₃; split <;> simp
theorem drawn (c : Clean d.g) (C) : eval d.g (piece (d.seedOf C) d.toss.2 C).run = some (d.N C) := by
  have := mt (gives_eval (nd_piece ..)).2 (c.finds (d.seedOf C) d.toss.2 C)
  unfold N
  generalize eval d.g (piece (d.seedOf C) d.toss.2 C).run = o at this ⊢
  cases o; exacts [(this rfl).elim, rfl]
theorem started {o} (h : Gives d.g (start d.p (d.seed i) i) o) : ∃ r, let d' : Rite S W D := { d with r := fun _ => r }
    o = some (.one (d'.e₁ i), d'.a₁ i) := by
  obtain ⟨r, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
  refine ⟨r, ((gives_eval (q := OptionT.mk _) ?_).1 h).trans ?_⟩
  · exact fun _ _ _ _ _ => noDraw_optionBind (noDraw_optionMapM fun _ => noDraw_optionBind (noDraw_optionMapM fun _ => nd_H _) fun _ => nd_H _)
      fun _ => trivial
  · refine (eval_optionBind d.g ((above i).mapM fun j => do H (.dealDigest d.pid i j (← dealSeeds _ i j))) _).trans ?_
    rw [eval_optionMapM, mapM_of (fun j => d.g (.h (.dealDigest d.pid i j []))) fun j hj => by
      simp only [eval_optionBind, eval_payload, Option.bind_some, eval_H, payloadOf, sent_nil (mem_above.1 hj).ne', List.map_nil]]
    rfl
theorem one_eq {s} (a : d.Signed "round" d.entry s) : eval d.g ((d.a₁ i).step d.p (d.seed i) i (.one d.e₁)).run = some (.two (d.e₂ i s), some (d.a₂ i s)) := by
  simp only [a₁, Run.step, eval_optionBind, eval_H, Option.bind_some, eval_test, eval_all, eval_view, eval_optionPure, eval_hostSign, bind_test]
  refine step ⟨trivial, fun j => List.length_map _⟩ (step (fun j _ => if_pos fun k hk => if_pos (d.deal_eq (mem_above.1 (List.mem_of_mem_filter hk)))) ?_)
  exact (congrArg (Option.bind · _) ((eval_hostSign ..).trans (a i).1)).trans rfl
theorem two_eq (w : Works d.g) (c : Clean d.g) {s} (a : d.Signed "round" d.entry s) : eval d.g ((d.a₂ i s).step d.p (d.seed i) i (.two (d.e₂ · s))).run =
    some (.three (d.e₃ i) ((above i).map fun j => (d.out i j).1) ((dealtBy i).map fun C => (d.N C).1), some (d.a₃ i)) := by
  simp only [a₂, Run.step, eval_optionBind, eval_H, Option.bind_some, eval_test, eval_all, eval_view, eval_optionPure, if_true, eval_expand, eval_keyId,
    bind_test, eval_optionMapM, eval_payload]
  refine step (fun j _ => if_pos (a j).2) (step (fun j => (w.opens _ _ 0 0 0 (d.m₂ j).ek).1) (step (fun j _ => if_pos rfl) ?_))
  rw [mapM_of (l := dealtBy i) d.N fun C hC => by have := d.drawn c C; rw [seedOf, lead_led.1 hC] at this; exact this,
    mapM_of (l := above i) (d.out i) fun j hj => by
      rw [payloadOf, sent_nil (mem_above.1 hj).ne']; exact if_pos (.inl rfl),
    Option.bind_some, mapM_some, Option.bind_some, Option.bind_some, List.zip_map_right, List.zip_eq_zipWith, List.zipWith_self, List.map_map, List.map_map,
    a₃, e₃]
  by_cases h : dealtBy i = []
  · simp only [if_pos h, eval_optionBind, eval_optionPure, Option.bind_some, eval_keyId, List.map_map]; rfl
  · simp only [if_neg h, eval_optionBind, eval_H, eval_test, eval_optionPure, Option.bind_some, eval_keyId, List.map_map, bind_test]
    rw [if_pos ⟨c.opening _ _, c.pads _ _ _⟩]; rfl
theorem three_eq (w : Works d.g) : eval d.g ((d.a₃ i).step d.p (d.seed i) i (.three d.e₃ (d.parcel i))).run = some (.four (d.e₄ i), some (d.a₄ i)) := by
  have pe {j} (h : j < i) : d.parcel i j = (d.out j i).1 := by rw [parcel, map_at _ (mem_above.2 h)]; rfl
  simp only [a₃, Run.step, eval_optionBind, eval_H, Option.bind_some, eval_test, eval_view, eval_optionPure, bind_test, eval_optionMapM, eval_all]
  refine step ⟨fun j => (d.shaped j).1, fun j hj => ?_, trivial⟩ ?_
  · rw [pe (mem_below.1 hj), sent_nil (mem_below.1 hj).ne']; rfl
  rw [mapM_of (fun j => (([] : List Key), d.give j i)) fun j hj => ?_, Option.bind_some, a₄, e₄]
  · refine step (fun j => (d.shaped j).2) (step (fun x hx => if_pos ?_) ?_)
    · rw [List.zip_map_right, List.zip_eq_zipWith, List.zipWith_self, List.map_map] at hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      exact d.deal_eq (mem_below.1 hj)
    by_cases h : dealtBy i = []
    · simp only [if_pos h, eval_optionBind, eval_optionPure, Option.bind_some]; rfl
    · simp only [if_neg h, eval_optionBind, eval_optionMap, eval_H, eval_optionPure, Option.map_some, Option.bind_some]; rfl
  have l := mem_below.1 hj
  have o : W.kem.dec (W.kem.gen (d.g (.h (.draw (d.run i) d.vw₁ .kem)))).2 (d.out j i).1.1 = (d.enc j i).2 := (w.opens ..).2
  rw [pe l, o]
  exact step (map_at _ (mem_above.2 l)) rfl
end Rite
end RimeCapped.Keygen.Finish
