import SpongeKem.RouteCalm
import Moulin.JSim
import Model.AX.Lost
/-! The wrapper over any parties that keep four rules. -/
namespace Threshold.Moulin.Ora.Rt
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AX Fields MM Spec Classical Orc
open E2E.AK hiding under
open E2E.SK (All)
variable {α β S : Type} {Q : α → List Bytes → Prop} {tr : List Bytes} {kn : List (Bytes × Y)} {n : Nat} {x : Bytes} {T T' : AP K α}
  {G G' : Y → AP K α}

theorem bind_self {A B : Type} (X : Prog A B α) : X.bind .ret = X := by
  induction X with
  | ret a => rfl
  | ask q k ih => exact congrArg _ (funext ih)
  | coin d k ih => exact congrArg _ (funext ih)
theorem asks_then {A B : Type} {p : A → Prop} {X : Prog A B α} {f : α → Prog A B β} (h : Asks p X) (hf : ∀ a, Asks p (f a)) : Asks p (X.bind f) := by
  induction X with
  | ret a => exact hf a
  | ask q k ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩
  | coin d k ih => exact fun b => ih b (h b)
theorem asks_up {X : BP K α} (h : Asks calmQ X) : Asks calmA (AX.up X) := by
  induction X with
  | ret a => rw [AX.up]; trivial
  | ask q k ih => rw [AX.up]; exact ⟨h.1, fun a => by cases a <;> first | exact ih _ (h.2 _) | exact fun e => e.elim⟩
  | coin d k ih => rw [AX.up]; exact fun b => ih b (h b)
/-- T asks H on x and goes on as G. -/
def Asked (x : Bytes) (T : AP K α) (G : Y → AP K α) : Prop := ∃ k, T = .ask (.q (.hash x)) k ∧ ∀ y, k (.a (.y y)) = G y
theorem Asked.bind (h : Asked x T G) (f : α → AP K β) : Asked x (T.bind f) fun y => (G y).bind f := by
  obtain ⟨k, rfl, e⟩ := h
  exact ⟨_, rfl, fun y => congrArg (·.bind f) (e y)⟩
theorem Asked.all (h : Asked x T G) {p : α → Prop} (a : All p T) (y) : All p (G y) := by
  obtain ⟨k, rfl, e⟩ := h
  exact e y ▸ a _
theorem Asked.note (h : Asked x T G) (j : JPt (pt x) → x.take 64 ∈ tr)
    (f : ∀ y, Fine Q (if x.length = 1952 then bytesOf y :: tr else tr) ((x, y) :: kn) n (G y)) : Fine Q tr kn (n + 1) T := by
  obtain ⟨k, rfl, e⟩ := h
  exact .note j fun y => (e y).symm ▸ f y
theorem Asked.again (h : Asked x T G) {y} (m : (x, y) ∈ kn) (f : Fine Q tr kn n (G y)) : Fine Q tr kn n T := by
  obtain ⟨k, rfl, e⟩ := h
  exact .again m ((e y).symm ▸ f)
theorem Asked.more (h : Asked x T G) (f : ∀ y, Pre T' (G y)) : Pre T' T := by
  obtain ⟨k, rfl, e⟩ := h
  exact .more fun y => (e y).symm ▸ f y
theorem Asked.both (h : Asked x T G) (h' : Asked x T' G) : Pre T T' := by
  obtain ⟨k, rfl, e⟩ := h
  obtain ⟨k', rfl, e'⟩ := h'
  exact .both fun y => by rw [e, e']; exact .refl _
theorem Pre.bind (h : Pre T T') (f : α → AP K β) : Pre (T.bind f) (T'.bind f) := by
  induction h with
  | refl T => exact .refl _
  | more _ ih => exact .more ih
  | both _ ih => exact .both ih
theorem Fine.map {Q' : β → List Bytes → Prop} (h : Fine Q tr kn n T) {f : α → β} (e : ∀ a t, Q a t → Q' (f a) t) : Fine Q' tr kn n (T.map f) := by
  induction h with
  | calm a b => exact .calm (asks_then a fun _ => trivial) (b.bind fun a => e a _)
  | note j _ ih => exact .note j ih
  | again m _ ih => exact .again m ih
theorem asked_up (x : Bytes) (f : Y → BP K α) : Asked x (AX.up ((getY (.hash x)).bind f)) fun y => AX.up (f y) :=
  ⟨_, by rw [getY, Prog.bind, AX.up], fun _ => rfl⟩
theorem asked_lift (x : Bytes) (k : Y → Prog Bytes Y β) (f : β → BP K α) :
    Asked x (AX.up ((liftB (.ask x k)).bind f)) fun y => AX.up ((liftB (k y)).bind f) := by
  rw [liftB, bind_bind]; exact asked_up ..
theorem fine_mu {k : Key} {M : Bytes} {f : Y → BP K β} {g : β → AP K α} (hf : ∀ μ, Asks calmQ (f μ)) (hg : ∀ a, Asks calmA (g a))
    (a : All (Q · tr) ((AX.up ((liftB (muProg k M)).bind f)).bind g)) (y y' : Y) :
    Fine Q tr [(bytesOf y ++ M, y'), (k.pk, y)] n ((AX.up ((liftB (muProg k M)).bind f)).bind g) :=
  have a1 : Asked k.pk ((AX.up ((liftB (muProg k M)).bind f)).bind g) fun y => (AX.up ((liftB (E2E.askH (bytesOf y ++ M))).bind f)).bind g :=
    (asked_lift ..).bind g
  have a2 : Asked (bytesOf y ++ M) ((AX.up ((liftB (E2E.askH (bytesOf y ++ M))).bind f)).bind g) fun μ => (AX.up (f μ)).bind g :=
    (asked_lift ..).bind g
  a1.again (List.mem_cons_of_mem _ List.mem_cons_self)
    (a2.again List.mem_cons_self (.calm (asks_then (asks_up (hf _)) hg) (a2.all (a1.all a y) y')))

noncomputable def nextOk (ok : Party → Prop) (l : List (Party × E2E.Head)) : RCmd K → RAns K → List (Party × E2E.Head)
  | .copy h, _ => l ++ l[h]?.toList.filter (ok ·.1)
  | q, a => next l q a
variable {hd : S → RCmd K → AP K (RAns K × S)}
section
variable (hh : ∀ z x, Asked x (hd z (.hash x)) fun y => .ret (.y y, z)) (z : S)
include hh
theorem asked_askT (tr : List Bytes) (x : Bytes) :
    Asked x ((askT tr x).via hd z) fun y => .ret ((y, if x.length = 1952 then bytesOf y :: tr else tr), z) := (hh z x).bind _
variable (k : Key) (M : Bytes) (X : List Bytes × S → AP K α)
theorem asked_ahead : Asked k.pk (((ahead tr k M).via hd z).bind X) fun y =>
    ((askT (bytesOf y :: tr) (bytesOf y ++ M)).via hd z).bind fun r => X (r.1.2, r.2) := by
  have := (asked_askT hh z tr k.pk).bind fun a => ((askT a.1.2 (bytesOf a.1.1 ++ M)).via hd a.2).bind fun r => X (r.1.2, r.2)
  simp only [pk_length, if_true] at this
  simp only [ahead, Prog.map, via_bind, bind_bind]
  exact this
theorem fine_ahead (f : ∀ t y y', Fine Q t [(bytesOf y ++ M, y'), (k.pk, y)] n (X (t, z))) :
    Fine Q tr [] (n + 2) (((ahead tr k M).via hd z).bind X) := by
  refine (asked_ahead hh z k M X).note (fun j => ?_) fun y => ?_
  · have := j.2.2.2
    rw [show (pt k.pk).2.1 = k.pk from rfl, pk_length] at this; omega
  · rw [if_pos (pk_length k)]
    refine ((asked_askT hh z _ _).bind _).note (fun _ => ?_) fun y' => f _ y y'
    rw [List.take_left' (E2E.PF.bytesOf_length y)]; exact List.mem_cons_self
theorem pre_ahead (f : ∀ t, Pre T (X (t, z))) : Pre T (((ahead tr k M).via hd z).bind X) :=
  (asked_ahead hh z k M X).more fun _ => ((asked_askT hh z _ _).bind _).more fun _ => f _
theorem ends_ok {E : Env} (o : Out) (fin : Out → S → AP K Bool)
    (hf : fin o z = .ret false ∨ fin o z = AX.up (liftB (verifyProg E o.1 o.2.1 o.2.2))) :
    let T := (((ahead tr o.1 o.2.1).map fun _ => o).via hd z).bind fun r => fin r.1 r.2
    Pre (fin o z) T ∧ Fine (fun _ _ => True) tr [] 2 T := by
  simp only [Prog.map, via_bind, bind_bind]
  refine ⟨pre_ahead hh z _ _ _ fun _ => .refl _, fine_ahead (n := 0) hh z _ _ _ fun t y y' => ?_⟩
  show Fine _ _ _ _ (fin o z)
  rcases hf with e | e <;> rw [e]
  · exact .calm trivial trivial
  · rcases calm_verify (K := K) (E := E) o.1 o.2.1 o.2.2 with c | ⟨f, c, d⟩ <;> rw [c]
    · exact .calm trivial trivial
    · rw [← bind_self (AX.up _)]
      exact fine_mu d (fun _ => by trivial) (SK.All.triv _) y y'
end
structure Rules (hd : S → RCmd K → AP K (RAns K × S)) (hds : S → List (Party × E2E.Head)) (ok : Party → Prop) (P : S → Prop) : Prop where
  hash : ∀ z x, Asked x (hd z (.hash x)) fun y => .ret (.y y, z)
  calm : ∀ z q, (∀ x, q ≠ .hash x) → (∀ n ms I M, q ≠ .request n ms I M) → Asks calmA (hd z q)
  request : ∀ z n ms I M, Asks calmA (hd z (.request n ms I M)) ∨ ∃ k, ∃ f : Y → RP K, ∃ g, (hds z)[n]?.bind (·.2.kh) = some k ∧
    hd z (.request n ms I M) = (AX.up ((liftB (muProg k M)).bind f)).map g ∧ ∀ μ, Asks calmQ (f μ)
  heads : ∀ z q, P z → All (fun r => nextOk ok (hds z) q r.1 = hds r.2 ∧ P r.2) (hd z q)
variable {hds ok P} (O : Tbl) (s : Notes)
theorem turn_plain {q : RCmd K} (h : ∀ x, q ≠ .hash x) (h' : ∀ n ms I M, q ≠ .request n ms I M) :
    turn O ok s q = .ask q fun a => .ret (a, s.1, nextOk ok s.2 q a) := by
  cases q with
  | hash x => exact absurd rfl (h x)
  | request => exact absurd rfl (h' _ _ _ _)
  | task => rw [turn]; congr 1; funext a; cases a <;> rfl
  | _ => rfl
theorem turn_ok (R : Rules hd hds ok P) {q : RCmd K} (h : ∀ x, q = .hash x → ¬ (JPt (pt x) ∧ x.take 64 ∉ s.1)) :
    (∀ O', turn O' ok s q = turn O ok s q) ∧ ∀ z, Pre (hd z q) (((turn O ok s q).via hd z).map fun r => (r.1.1, r.2)) ∧
      (s.2 = hds z → P z → Fine (fun r t => t = r.1.2.1 ∧ r.1.2.2 = hds r.2 ∧ P r.2) s.1 [] (q.isHash + 2 * q.isMsg) ((turn O ok s q).via hd z)) := by
  have back : ∀ z (v : RAns K → Notes), ((hd z q).bind fun r => Prog.ret ((r.1, v r.1), r.2)).map (fun r => (r.1.1, r.2)) = hd z q :=
    fun z v => (bind_bind ..).trans (bind_self _)
  by_cases c : ∃ x, q = .hash x
  · obtain ⟨x, rfl⟩ := c
    have e : ∀ O, turn O ok s (.hash x) = (askT s.1 x).map fun a => (.y a.1, a.2, s.2) := fun O => if_neg (h x rfl)
    refine ⟨fun O' => by rw [e, e], fun z => ?_⟩
    rw [e, Prog.map, Prog.map, via_bind]
    have a := asked_askT R.hash z s.1 x
    exact ⟨(R.hash z x).both ((a.bind _).bind _), fun i p => (a.bind _).note (n := 0)
      (fun j => byContradiction fun m => h x rfl ⟨j, m⟩) fun y => .calm trivial ⟨rfl, i, p⟩⟩
  by_cases c' : ∃ n ms I M, q = .request n ms I M
  · obtain ⟨n, ms, I, M, rfl⟩ := c'
    refine ⟨fun _ => rfl, fun z => ?_⟩
    have all : ∀ t, s.2 = hds z → P z → All (fun r : (RAns K × Notes) × S => t = r.1.2.1 ∧ r.1.2.2 = hds r.2 ∧ P r.2)
        ((hd z (.request n ms I M)).bind fun r => Prog.ret ((r.1, t, s.2), r.2)) := fun t i p =>
      (R.heads z _ p).bind fun r a => ⟨rfl, i.trans a.1, a.2⟩
    rw [turn, via_bind]
    cases e : s.2[n]?.bind (·.2.kh) with
    | none =>
      refine ⟨by rw [← back z fun _ => s]; exact .refl _, fun i p => .calm (asks_then (X := hd z _) ?_ fun _ => trivial) (all _ i p)⟩
      exact (R.request z n ms I M).resolve_right fun ⟨k, _, _, a, _⟩ => by rw [← i, e] at a; cases a
    | some k =>
      refine ⟨?_, fun i p => fine_ahead (n := 0) R.hash z k M _ fun t y y' => ?_⟩
      · rw [Prog.map, bind_bind]
        exact pre_ahead R.hash z k M _ fun t => by rw [← back z fun _ => (t, s.2)]; exact .refl _
      · have b := all t i p
        show Fine _ _ _ _ ((hd z (.request n ms I M)).bind fun r => Prog.ret ((r.1, t, s.2), r.2))
        rcases R.request z n ms I M with a | ⟨k', f, g, a1, a2, a3⟩
        · exact .calm (asks_then a fun _ => trivial) b
        · rw [← i, e] at a1; cases a1
          rw [a2, map_bind'] at b ⊢
          exact fine_mu a3 (fun _ => by trivial) b y y'
  have n1 : ∀ x, q ≠ .hash x := fun x e => c ⟨x, e⟩
  have n2 : ∀ n ms I M, q ≠ .request n ms I M := fun n ms I M e => c' ⟨n, ms, I, M, e⟩
  refine ⟨fun O' => by rw [turn_plain _ _ n1 n2, turn_plain _ _ n1 n2], fun z => ?_⟩
  rw [turn_plain _ _ n1 n2]
  exact ⟨by rw [← back z fun a => (s.1, nextOk ok s.2 q a)]; exact .refl _, fun i p =>
    .calm (asks_then (R.calm z q n1 n2) fun _ => trivial) ((R.heads z q p).bind fun r a => ⟨rfl, i ▸ a.1, a.2⟩)⟩
end Threshold.Moulin.Ora.Rt
