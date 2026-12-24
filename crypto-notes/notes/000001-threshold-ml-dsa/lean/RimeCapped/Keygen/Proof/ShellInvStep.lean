import RimeCapped.Keygen.Proof.ShellInvEval
import RimeCapped.Keygen.Proof.ShellSpec
open Common Common.Hop
noncomputable section
set_option linter.unusedSimpArgs false
namespace RimeCapped.Keygen.Hops.Shell
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} (o : (z : Ora T) → z.Ans) (p : Description G) (i : Party G)
abbrev pidOf : Dig := o (.h (.description p))
theorem some_unit (c : Prop) [Decidable c] : (if c then some () else none) = some () ↔ c := by split_ifs <;> simp [*]
theorem ite_eq {α : Type} {c d : Prop} {_ : Decidable c} {_ : Decidable d} {x y : Option α} (h : c ↔ d) (e : d → x = y) :
    (if c then x else none) = if d then y else none := by by_cases k : d <;> simp [h, k, e]
theorem zip_self {α : Type} (l : List α) : l.zip l = l.map fun a => (a, a) := by induction l <;> simp [*]
theorem mapM_of {ι α : Type} (l : List ι) {h : ι → Option α} (c : ι → Prop) (f : ι → α) (e : ∀ i, h i = if c i then some (f i) else none) :
    l.mapM h = if ∀ i ∈ l, c i then some (l.map f) else none := by rw [funext e, mapM_ite]

def Test₁ (mine : FirstEntry) (e : Party G → FirstEntry) : Prop := (e i = mine ∧ ∀ j, (e j).deals.length = (above j).length) ∧
  ∀ j, ∀ k ∈ above j, sent j k = [] → (e j).deal j k = some (o (.h (.dealDigest (pidOf o p) j k [])))
def view₁ (e : Party G → FirstEntry) : Dig := viewOf o (pidOf o p) 1 fun j => .one (e j)
def secondOf (sigma rs V : Dig) : SecondEntry G := ⟨(G.W.kem.gen (o (.h (.draw sigma V .kem)))).1, o (.h (.dealDraw rs .coin))⟩
def flightOf (V : Dig) (j : Party G) (m : SecondEntry G) : Dig := o (.h (.round V 2 (number j) (o (.h (.entry (.two m))))))
theorem step_one (seed : Key) (sigma rs : Dig) (mine : FirstEntry) (e : Party G → FirstEntry) :
    Hop.eval o (Run.step (T := T) p seed i (.one sigma rs mine) (.one e)).run = if Test₁ o p i mine e then
      let V := view₁ o p e; let m := secondOf o sigma rs V
      (sigOf o seed "round" (flightOf o V i m) (o (.h (.draw sigma V .sig)))).map fun s => (.two (m, s), some (.two sigma rs V e (m, s)))
    else none := by
  simp only [Run.step, eval_optionBind, eval_H, eval_expand, eval_test, eval_need, eval_all, eval_discard, eval_optionPure, eval_optionFail,
    eval_optionMap, eval_optionMapM, eval_ite, mapM_some, mapM_ite, bind_test, ite_ite, Option.bind_some, Option.map_some, eval_view,
    eval_payload, eval_keyId, eval_hostSign, some_unit]
  refine ite_eq ?_ fun _ => by rw [Option.map_eq_bind]; rfl
  simp [Test₁, parties]
theorem plan_one (sigma rs : Dig) (mine : FirstEntry) (e : Party G → FirstEntry) :
    Hop.eval o (plan (T := T) p i (.one sigma rs mine) (.one e)).run = if Test₁ o p i mine e then
      let V := view₁ o p e; let m := secondOf o sigma rs V
      some (.sign "round" (flightOf o V i m) (o (.h (.draw sigma V .sig))) fun s => (.two (m, s), some (.two sigma rs V e (m, s))), 0)
    else none := by
  simp only [plan, eval_optionBind, eval_H, eval_expand, eval_test, eval_need, eval_all, eval_discard, eval_optionPure, eval_optionFail,
    eval_optionMap, eval_optionMapM, eval_ite, mapM_some, mapM_ite, bind_test, ite_ite, Option.bind_some, Option.map_some, eval_view,
    eval_payload, eval_keyId, eval_hostSign, some_unit]
  refine ite_eq ?_ fun _ => rfl
  simp [Test₁, parties]

def Test₂ (V₁ : Dig) (e₁ : Party G → FirstEntry) (mine : SecondEntry G × G.W.identity.Sig) (e : Party G → SecondEntry G × G.W.identity.Sig) : Prop := e i = mine ∧
  (∀ j, j ≠ i → G.W.identity.verify (p.keys j) (context "round") (flightOf o V₁ j (e j).1).bytes (e j).2) ∧
  (∀ j, G.W.kem.valid (e j).1.ek) ∧ ∀ j, o (.h (.coin (pidOf o p) j (e j).1.coin)) = (e₁ j).coin
def view₂ (V₁ : Dig) (e : Party G → SecondEntry G) : Dig := viewOf o V₁ 2 fun j => .two (e j)
def encOf (sigma V₂ : Dig) (j : Party G) (ek : G.W.kem.EK) : G.W.kem.CT × Key := G.W.kem.enc ek (o (.h (.draw sigma V₂ (.m (number j) ek))))
def pairAt (sigma V₂ : Dig) (j : Party G) (ek : G.W.kem.EK) : Dig :=
  o (.h (.pair (encOf o sigma V₂ j ek).2 V₂ (number i) (number j) (encOf o sigma V₂ j ek).1))
def outOf (sigma rs V₂ : Dig) (j : Party G) (ek : G.W.kem.EK) : Parcel G × Dig × Dig :=
  let s := pairAt o i sigma V₂ j ek; let x := hide (payloadOf o rs i j) (o (.h (.pad s)))
  (((encOf o sigma V₂ j ek).1, x), o (.h (.tag s x)), o (.h (.give s)))
def piecesOf (rs sid : Dig) : Option (List (Tried G × Pair)) := (dealtBy i).mapM fun C => Hop.eval o (piece (T := T) (o (.h (.dealDraw rs (.seed C)))) sid C).run
def thirdOf (sigma rs V₂ : Dig) (rho : Key) (sid : Dig) (e : Party G → SecondEntry G) (E : List (Tried G × Pair)) : ThirdEntry G :=
  let k : Key × Key := o (.h (.rootKey (o (.h (.dealDraw rs .root)))))
  let x : Dig × (Fin (dealtBy i).length → Wide) := o (.h (.image V₂ i (o (.h (.dealDraw rs (.opening V₂))))))
  ⟨(above i).map fun j => (outOf o i sigma rs V₂ j (e j).ek).2.1, idOf o k.1 sid i i,
    if G.pairs then (above i).map fun j => idOf o (o (.h (.pairKey (outOf o i sigma rs V₂ j (e j).ek).2.2))) sid i j else [],
    if G.pairs then none else some (G.W.identity.gen k.2).1,
    if dealtBy i = [] then none else some (x.1, List.zipWith Wide.xor (E.map fun y => Wide.of (G.image (o (.a rho)) y.2)) (List.ofFn x.2))⟩
def Should₂ (sigma rs V₂ : Dig) (e : Party G → SecondEntry G) : Prop :=
  (∀ j ∈ above i, payloadOf o rs i j = [] ∨ (outOf o i sigma rs V₂ j (e j).ek).1.2 ≠ payloadOf o rs i j) ∧
  (dealtBy i ≠ [] → o (.h (.dealDraw rs (.opening V₂))) ≠ 0 ∧ ∀ k, (o (.h (.image V₂ i (o (.h (.dealDraw rs (.opening V₂))))))).2 k ≠ 0)
theorem step_two (seed : Key) (sigma rs V₁ : Dig) (e₁ : Party G → FirstEntry) (mine : SecondEntry G × G.W.identity.Sig) (e : Party G → SecondEntry G × G.W.identity.Sig) :
    Hop.eval o (Run.step (T := T) p seed i (.two sigma rs V₁ e₁ mine) (.two e)).run = if Test₂ o p i V₁ e₁ mine e then
      let V₂ := view₂ o V₁ fun j => (e j).1; let t : Key × Dig := o (.h (.rho V₁ fun j => (e j).1.coin))
      let out := (above i).map fun j => outOf o i sigma rs V₂ j (e j).1.ek
      if Should₂ o i sigma rs V₂ fun j => (e j).1 then (piecesOf o i rs t.2).map fun E => let m := thirdOf o i sigma rs V₂ t.1 t.2 (fun j => (e j).1) E
        (.three m (out.map (·.1)) (E.map (·.1)),
          some (.three sigma rs V₁ V₂ e₁ t.1 t.2 (fun j => (out[(above i).idxOf j]?.map (·.2.2)).getD 0) m))
      else none
    else none := by
  conv_lhs => simp only [Run.step, eval_optionBind, eval_H, eval_expand, eval_test, eval_need, eval_all, eval_discard, eval_optionPure, eval_optionFail,
    eval_optionMap, eval_optionMapM, eval_ite, mapM_some, mapM_ite, bind_test, ite_ite, Option.bind_some, Option.map_some, eval_view,
    eval_payload, eval_keyId, eval_hostSign, some_unit]
  refine ite_eq ?_ fun _ => ?_
  · simp [Test₂, parties, others, flightOf]
  rw [mapM_of (above i) (fun j => payloadOf o rs i j = [] ∨ (outOf o i sigma rs (view₂ o V₁ fun j => (e j).1) j (e j).1.ek).1.2 ≠ payloadOf o rs i j)
    (fun j => outOf o i sigma rs (view₂ o V₁ fun j => (e j).1) j (e j).1.ek) fun j => by exact ite_eq Iff.rfl fun _ => rfl]
  by_cases b : Should₂ o i sigma rs (view₂ o V₁ fun j => (e j).1) fun j => (e j).1
  · rw [if_pos b.1]; simp only [if_pos b, Option.bind_some]
    by_cases h : G.pairs = true <;> by_cases h' : dealtBy i = [] <;>
      simp only [h, if_pos, h', if_true, if_false, piecesOf, thirdOf, Option.map_eq_bind, List.zip_map_right, List.map_map, zip_self, Bool.false_eq_true] <;>
      first | rfl | exact congrArg _ (funext fun _ => (if_pos (b.2 h')).trans rfl)
  · simp only [if_neg b]
    by_cases a : ∀ j ∈ above i, payloadOf o rs i j = [] ∨ (outOf o i sigma rs (view₂ o V₁ fun j => (e j).1) j (e j).1.ek).1.2 ≠ payloadOf o rs i j
    · have h' : dealtBy i ≠ [] := fun h' => b ⟨a, fun n => absurd h' n⟩
      rw [if_pos a, Option.bind_some]
      split <;> refine Option.bind_eq_none_iff.2 fun _ _ => if_neg fun c => b ⟨a, fun _ => c⟩
    · rw [if_neg a]; rfl

def takeAt (sigma V₁ V₂ : Dig) (j : Party G) (ct : G.W.kem.CT) : Dig :=
  o (.h (.pair (G.W.kem.dec (G.W.kem.gen (o (.h (.draw sigma V₁ .kem)))).2 ct) V₂ (number j) (number i) ct))
def gotOf (sigma V₁ V₂ : Dig) (j : Party G) (x : Parcel G) : List Key × Dig :=
  (hide x.2 (o (.h (.pad (takeAt o i sigma V₁ V₂ j x.1)))), o (.h (.give (takeAt o i sigma V₁ V₂ j x.1))))
def Test₃ (sigma V₁ V₂ : Dig) (e₁ : Party G → FirstEntry) (mine : ThirdEntry G) (e : Party G → ThirdEntry G) (parcel : Party G → Parcel G) : Prop :=
  ((∀ j, (e j).tags.length = (above j).length) ∧ (∀ j ∈ below i, (parcel j).2.length = (sent j i).length) ∧ e i = mine) ∧
  (∀ j ∈ below i, (e j).tags[(above j).idxOf i]? = some (o (.h (.tag (takeAt o i sigma V₁ V₂ j (parcel j).1) (parcel j).2)))) ∧
  (∀ j, Listed j (e j).pairIds (e j).sessionKey ∧ (e j).images.map (·.2.length) = if dealtBy j = [] then none else some (dealtBy j).length) ∧
  ∀ j ∈ below i, (e₁ j).deal j i = some (o (.h (.dealDigest (pidOf o p) j i (gotOf o i sigma V₁ V₂ j (parcel j)).1)))
def view₃ (V₂ : Dig) (e : Party G → ThirdEntry G) : Dig := viewOf o V₂ 3 fun j => .three (e j)
def siAt (rs V₂ : Dig) : Option Seed := if dealtBy i = [] then none else some (o (.h (.dealDraw rs (.opening V₂))))
theorem step_three (seed : Key) (sigma rs V₁ V₂ : Dig) (e₁ : Party G → FirstEntry) (rho : Key) (sid : Dig) (k : Party G → Dig) (mine : ThirdEntry G)
    (e : Party G → ThirdEntry G) (parcel : Party G → Parcel G) :
    Hop.eval o (Run.step (T := T) p seed i (.three sigma rs V₁ V₂ e₁ rho sid k mine) (.three e parcel)).run =
    if Test₃ o p i sigma V₁ V₂ e₁ mine e parcel then
      let got := (below i).map fun j => gotOf o i sigma V₁ V₂ j (parcel j)
      some (.four (siAt o i rs V₂), some (.four sigma rs V₂ (view₃ o V₂ e) rho sid e (fun j => (got[j.val]?.map (·.2)).getD (k j))
        (fun j => (got[j.val]?.map (·.1)).getD []) (siAt o i rs V₂)))
    else none := by
  simp only [Run.step, eval_optionBind, eval_H, eval_expand, eval_test, eval_need, eval_all, eval_discard, eval_optionPure, eval_optionFail,
    eval_optionMap, eval_optionMapM, eval_ite, mapM_some, mapM_ite, bind_test, ite_ite, Option.bind_some, Option.map_some, eval_view,
    eval_payload, eval_keyId, eval_hostSign, some_unit]
  rw [mapM_of (below i) (fun j => (e j).tags[(above j).idxOf i]? = some (o (.h (.tag (takeAt o i sigma V₁ V₂ j (parcel j).1) (parcel j).2))))
    (fun j => gotOf o i sigma V₁ V₂ j (parcel j)) fun j => by exact ite_eq Iff.rfl fun _ => rfl]
  by_cases h : dealtBy i = [] <;> simp only [h, if_true, if_false, siAt, bind_ite, ite_ite] <;>
    refine ite_eq ?_ (fun _ => rfl) <;>
    simp only [Test₃, List.zip_map_right, zip_self, List.map_map, List.forall_mem_map, comp, Prod.map, id, and_assoc]

def padsOf (V₂ : Dig) (e : Party G → Option Seed) : List (List Wide) := (parties G).map fun j =>
  (e j).elim [] fun si => List.ofFn (o (.h (.image V₂ j si))).2
def imOf (V₂ : Dig) (e₃ : Party G → ThirdEntry G) (e : Party G → Option Seed) (C : PieceSet G) : Option (Vec 6 Fq) := do
  let j ← dealer C; let k := (dealtBy j).idxOf C
  Wide.read (Wide.xor (← (← (e₃ j).images).2[k]?) (← (← (padsOf o V₂ e)[j.val]?)[k]?))
def Test₄ (V₂ : Dig) (e₃ : Party G → ThirdEntry G) (mine : Option Seed) (e : Party G → Option Seed) : Prop :=
  (e i = mine ∧ ∀ j, (e j).isSome ↔ dealtBy j ≠ []) ∧ (∀ j, ∀ si ∈ e j, (e₃ j).images.map (·.1) = some (o (.h (.image V₂ j si))).1) ∧
  (∀ C, (imOf o V₂ e₃ e C).isSome) ∧ ∀ C ∈ held i, (dealer C).isSome
def publicOf (V₂ : Dig) (rho : Key) (sid : Dig) (e₃ : Party G → ThirdEntry G) (e : Party G → Option Seed) : Public G :=
  ⟨rho, sid, fun j => ((e₃ j).rootId, (e₃ j).pairIds, (e₃ j).sessionKey), fun C => (imOf o V₂ e₃ e C).getD 0⟩
def view₄ (V₃ : Dig) (e : Party G → Option Seed) : Dig := viewOf o V₃ 4 fun j => .four (e j)
def gidOf (V : Dig) (P : Public G) : Dig := o (.h (.group (pidOf o p) V (o (.h (.publicValues P)))))
def seedOf (rs : Dig) (got : Party G → List Key) (C : PieceSet G) : Key :=
  (dealer C).elim 0 fun j => if j = i then o (.h (.dealDraw rs (.seed C))) else (got j).getD ((sent j i).idxOf C) 0
def numberOf (x : Key) (sid : Dig) (C : PieceSet G) : Fin 64 := ((Hop.eval o (piece (T := T) x sid C).run).map (·.1.1)).getD 0
def Found (rs sid : Dig) (got : Party G → List Key) : Prop :=
  ∀ C ∈ held i, (Hop.eval o (piece (T := T) (seedOf o i rs got C) sid C).run).isSome
def keysOf (rs : Dig) (s : Party G → Dig) : List Key :=
  o (.h (.dealDraw rs .root)) :: if G.pairs then (others i).map fun j => o (.h (.pairKey (s j))) else []
def heldOf (rs sid : Dig) (got : Party G → List Key) : List (Key × Fin 64) :=
  (held i).map fun C => (seedOf o i rs got C, numberOf o (seedOf o i rs got C) sid C)
def secretOf (rs sid : Dig) (s : Party G → Dig) (got : Party G → List Key) : Bytes := packed (keysOf o i rs s) (heldOf o i rs sid got)
theorem eval_reach (rs V₂ V₃ : Dig) (rho : Key) (sid : Dig) (e₃ : Party G → ThirdEntry G) (s : Party G → Dig) (got : Party G → List Key)
    (mine : Option Seed) (e : Party G → Option Seed) : Hop.eval o (reach (T := T) p i rs V₂ V₃ rho sid e₃ s got mine e).run =
    if Test₄ o i V₂ e₃ mine e ∧ Found o i rs sid got then let P := publicOf o V₂ rho sid e₃ e
      some (view₄ o V₃ e, P, gidOf o p (view₄ o V₃ e) P, secretOf o i rs sid s got) else none := by
  simp only [reach, eval_optionBind, eval_H, eval_expand, eval_test, eval_need, eval_all, eval_discard, eval_optionPure, eval_optionFail,
    eval_optionMap, eval_optionMapM, eval_ite, mapM_some, mapM_ite, bind_test, ite_ite, Option.bind_some, Option.map_some, eval_view,
    eval_payload, eval_keyId, eval_hostSign, some_unit]
  have a (j : Party G) : Hop.eval o ((e j).elim (pure []) fun si => do
      let x ← H (T := T) (.image V₂ j si); test ((e₃ j).images.map (·.1) = some x.1); pure (List.ofFn x.2) : Y T (List Wide)).run =
      if ∀ si ∈ e j, (e₃ j).images.map (·.1) = some (o (.h (.image V₂ j si))).1 then
        some ((e j).elim [] fun si => List.ofFn (o (.h (.image V₂ j si))).2) else none := by
    cases e j with
    | none => simp
    | some si => simp only [Option.elim_some, eval_optionBind, eval_H, Option.bind_some, eval_test, bind_test, eval_optionPure]; exact ite_eq (by simp) fun _ => rfl
  by_cases h : G.pairs = true <;> simp only [h, if_true, if_false, a, mapM_ite, bind_ite, secretOf, keysOf, Bool.false_eq_true] <;>
    rw [mapM_of (held i) (fun C => (dealer C).isSome ∧ (Hop.eval o (piece (T := T) (seedOf o i rs got C) sid C).run).isSome)
      (fun C => (seedOf o i rs got C, numberOf o (seedOf o i rs got C) sid C)) fun C => by
        have k (x : Key) : ((Hop.eval o (piece (T := T) x sid C).run).bind fun y => some (x, y.1.1)) =
            if (Hop.eval o (piece (T := T) x sid C).run).isSome then some (x, numberOf o x sid C) else none := by
          unfold numberOf; cases Hop.eval o (piece (T := T) x sid C).run <;> rfl
        unfold seedOf
        cases dealer C with
        | none => simp
        | some j =>
          by_cases h : j = i <;> simp only [h, if_true, if_false, eval_optionBind, eval_H, eval_optionPure, Option.bind_some, Option.elim_some,
            Option.isSome_some, true_and] <;> exact k _] <;> simp only [bind_ite, ite_ite] <;>
    refine ite_eq ?_ (fun _ => rfl) <;>
    simp only [Test₄, Found, parties, List.mem_finRange, forall_true_left, and_assoc, forall_and, imp_and] <;> rfl
def boxOf (seed : Key) (gid : Dig) (secret : Bytes) : Box :=
  (xorBytes secret (B.bytes (o (.h (.box seed (o (.h (.mac seed gid (number i) secret))))))), o (.h (.mac seed gid (number i) secret)))
def Covers (b : Box) (secret : Bytes) : Prop := b.1 ≠ secret
theorem plan_four (sigma rs V₂ V₃ : Dig) (rho : Key) (sid : Dig) (e₃ : Party G → ThirdEntry G) (s : Party G → Dig) (got : Party G → List Key)
    (mine : Option Seed) (e : Party G → Option Seed) :
    Hop.eval o (plan (T := T) p i (.four sigma rs V₂ V₃ rho sid e₃ s got mine) (.four e)).run =
    (Hop.eval o (reach (T := T) p i rs V₂ V₃ rho sid e₃ s got mine e).run).bind fun x => let b := boxOf o i 0 x.2.2.1 x.2.2.2
      (Hop.eval o (unbox (T := T) 0 x.2.2.1 (number i) b).run).bind fun y => (Hop.eval o (load (T := T) x.2.1 i y).run).bind fun _ => if Covers b x.2.2.2 then some
        (.sign "certify" (o (.h (.certify x.2.2.1 (number i) b))) (o (.h (.draw sigma x.1 .sig))) fun z => (.certification x.1 x.2.1 (b, z), none), x.2.2.1) else none := by
  simp only [plan, eval_optionBind, eval_H, eval_expand, eval_test, eval_need, eval_all, eval_discard, eval_optionPure, eval_optionFail,
    eval_optionMap, eval_optionMapM, eval_ite, mapM_some, mapM_ite, bind_test, ite_ite, Option.bind_some, Option.map_some, eval_view,
    eval_payload, eval_keyId, eval_hostSign, Option.map_eq_bind, Option.bind_assoc]; rfl
theorem step_four (sigma rs V₂ V₃ : Dig) (rho : Key) (sid : Dig) (e₃ : Party G → ThirdEntry G) (s : Party G → Dig) (got : Party G → List Key)
    (mine : Option Seed) (e : Party G → Option Seed) :
    Hop.eval o (Run.step (T := T) p 0 i (.four sigma rs V₂ V₃ rho sid e₃ s got mine) (.four e)).run =
    (Hop.eval o (reach (T := T) p i rs V₂ V₃ rho sid e₃ s got mine e).run).bind fun x => let b := boxOf o i 0 x.2.2.1 x.2.2.2
      (Hop.eval o (unbox (T := T) 0 x.2.2.1 (number i) b).run).bind fun y => (Hop.eval o (load (T := T) x.2.1 i y).run).bind fun _ => if Covers b x.2.2.2 then
        (sigOf o 0 "certify" (o (.h (.certify x.2.2.1 (number i) b))) (o (.h (.draw sigma x.1 .sig)))).map fun z => (.certification x.1 x.2.1 (b, z), none) else none := by
  have k (b x) (y : Option (Message G × Option (Keygen.Run G))) : (if Covers b x then y else none) =
      (Hop.eval o (test (T := T) (b.1 ≠ x)).run).bind fun _ => y := by rw [eval_test, bind_test]; rfl
  simp only [k]
  by_cases h : G.pairs = true <;> simp only [Run.step, reach, eval_optionBind, eval_H, eval_discard, eval_optionPure, eval_hostSign,
    Option.bind_some, Option.map_eq_bind, Option.bind_assoc, h, if_true, if_false, Bool.false_eq_true] <;> rfl

def Checks (r : RecoveryData G) : Prop := (∀ j, Listed j (r.publicValues.ids j).2.1 (r.publicValues.ids j).2.2 ∧ (r.certifications j).1.1.length = secretSize j) ∧
  ∀ j, G.W.identity.verify (p.keys j) (context "certify") (B.bytes (o (.h (.certify (gidOf o p r.view r.publicValues) (number j) (r.certifications j).1)))) (r.certifications j).2
def groupOf (r : RecoveryData G) : Group G := ⟨gidOf o p r.view r.publicValues, r.publicValues.rho, o (.a r.publicValues.rho), r.publicValues.img, fun j => (r.publicValues.ids j).2.2⟩
theorem eval_check (r : RecoveryData G) : Hop.eval o (check (T := T) p r).run = if Checks o p r then some (groupOf o p r) else none := by
  simp only [check, eval_optionBind, eval_H, eval_expand, eval_test, eval_need, eval_all, eval_discard, eval_optionPure, eval_optionFail,
    eval_optionMap, eval_optionMapM, eval_ite, mapM_some, mapM_ite, bind_test, ite_ite, Option.bind_some, Option.map_some, eval_view,
    eval_payload, eval_keyId, eval_hostSign, some_unit]
  refine ite_eq ?_ fun _ => rfl
  simp [Checks, parties, gidOf]
theorem eval_recover (seed : Key) (r : RecoveryData G) : Hop.eval o (Keygen.recover (T := T) p seed i r).run = if Checks o p r then
    (Hop.eval o (unbox (T := T) seed (gidOf o p r.view r.publicValues) (number i) (r.certifications i).1).run).bind fun y =>
      (Hop.eval o (load (T := T) r.publicValues i y).run).map (groupOf o p r, ·) else none := by
  simp only [Keygen.recover, eval_optionBind, eval_check, eval_optionPure, Option.map_eq_bind]
  split_ifs <;> rfl
end RimeCapped.Keygen.Hops.Shell
