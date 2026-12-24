import Frm.PubMap
namespace Frm.Pub
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt Pb Pb' L X X' O O' A C α α' β β' : Type}
attribute [local irreducible] Dist.bind

/-- c is ≤ or ≥: a relation that expectations preserve. -/
def Kept (c : Rat → Rat → Prop) : Prop := ∀ {γ : Type} (d : Dist γ) (F F' : γ → Rat), (∀ x, c (F x) (F' x)) → c (d.E F) (d.E F')
theorem mono_le : Kept (· ≤ ·) := fun d _ _ h => E_mono d h
theorem mono_ge : Kept (· ≥ ·) := fun d _ _ h => E_mono d h

variable (c : Rat → Rat → Prop) (V : View Pb' X' O' Pb X O) (adm : List Nat → ((Nat → X) → O) → Prop)
  (R : Res (BH Pt (Req Pt L X O) X' O') (BB Pb' O') A C)
abbrev Hi (Pt Pb L X O A C α : Type) := Prog (BH Pt L X O ⊕ (Empty ⊕ A)) (BB Pb O ⊕ (Empty ⊕ C)) α
abbrev Lo (Pt Pb' L X O X' O' A C α : Type) := Prog (BH Pt (Req Pt L X O) X' O' ⊕ A) (BB Pb' O' ⊕ C) α
/-- T above the change of modules and T' below it move R alike, and their outputs are related by ρ. -/
def Alike (ρ : α → α' → Prop) (T : Hi Pt Pb L X O A C α) (T' : Lo Pt Pb' L X O X' O' A C α') : Prop :=
  ∀ s G G', (∀ a a' t, ρ a a' → c (G' (a', t)) (G (a, ((), t)))) →
    c ((T'.run R.sys.step s).E G') ((T.run ((narrow V adm).on R).sys.step ((), s)).E G)

variable {c V adm R} {ρ : α → α' → Prop}
theorem Alike.ret {a a'} (h : ρ a a') : Alike c V adm R ρ (.ret a) (.ret a') := fun s G G' k => by
  rw [E_ret, E_ret]; exact k _ _ _ h
theorem Alike.bind {ρ' : β → β' → Prop} {T T' k k'} (h : Alike c V adm R ρ T T') (hk : ∀ a a', ρ a a' → Alike c V adm R ρ' (k a) (k' a')) :
    Alike c V adm R ρ' (T.bind k) (T'.bind k') := fun s G G' w => by
  rw [E_run_bind, E_run_bind]; exact h s _ _ fun a a' t x => hk a a' x t G G' w
theorem Alike.refused {i r k T'} (a : ¬ adm r.G r.fn) (h : Alike c V adm R ρ (k (.inl (.bit false))) T') :
    Alike c V adm R ρ (.ask (.inl (.opn i r)) k) T' := fun s G G' w => by
  rw [E_ask, show (((narrow V adm).on R).sys.step ((), s) (.inl (.opn i r))).E _ = _ from
    (E_map _ _ _).trans ((E_wrap _ _ _ _ _ _).trans (by simp only [narrow, if_neg a]; exact E_ret _ _ _ _))]
  exact h s G G' w
variable (hc : Kept c)
include hc
theorem Alike.coin {d : Dist β} {k k'} (h : ∀ b, Alike c V adm R ρ (k b) (k' b)) : Alike c V adm R ρ (.coin d k) (.coin d k') :=
  fun s G G' w => by rw [E_coin, E_coin]; exact hc _ _ _ fun b => h b s G G' w
theorem Alike.adv {a k k'} (h : ∀ y, Alike c V adm R ρ (k (.inr (.inr y))) (k' (.inr y))) :
    Alike c V adm R ρ (.ask (.inr (.inr a)) k) (.ask (.inr a) k') := fun s G G' w => by
  rw [E_ask, E_ask, show (((narrow V adm).on R).sys.step ((), s) (.inr (.inr a))).E _ = _ from E_map2 _ _ _ _,
    show (R.sys.step s (.inr a)).E _ = _ from E_map _ _ _]
  exact hc _ _ _ fun y => h y.1 y.2 G G' w
theorem Alike.hon {q q' k k'} (e : (narrow V adm).hon () q = (call q').map fun a => (V.up a, ()))
    (h : ∀ y, Alike c V adm R ρ (k (.inl (V.up y))) (k' (.inl y))) :
    Alike c V adm R ρ (.ask (.inl q) k) (.ask (.inl q') k') := fun s G G' w => by
  have u : ∀ F, (((narrow V adm).on R).sys.step ((), s) (.inl q)).E F = (R.hon s q').E fun y => F (.inl (V.up y.1), ((), y.2)) :=
    fun F => (E_map _ _ _).trans ((E_wrap _ _ _ _ _ _).trans (by rw [e]; exact (E_run_map _ _ _ _ _).trans (E_call _ _ _ _)))
  rw [E_ask, E_ask, u, show (R.sys.step s (.inl q')).E _ = _ from E_map _ _ _]
  exact hc _ _ _ fun y => h y.1 y.2 G G' w
theorem Alike.allAdv {ι : Type} {a : ι → A} :
    ∀ l, Alike c V adm R Eq (askAll (fun j => .inr (.inr (a j))) l) (askAll (fun j => .inr (a j)) l)
  | [] => .ret rfl
  | _ :: l => Alike.adv hc fun _ => Alike.allAdv l
theorem Alike.allOpn {r} (a : adm r.G r.fn) :
    ∀ l, Alike c V adm R Eq (askAll (fun j => .inl (.opn j r)) l) (askAll (fun j => .inl (.opn j (V.low r))) l)
  | [] => .ret rfl
  | _ :: l => Alike.hon hc (if_pos a) fun _ => Alike.allOpn a l
theorem Alike.inR (P : Prog A C α) : Alike c V adm R Eq (inR (inR P)) (inR P) := by
  induction P with
  | ret x => exact .ret rfl
  | ask q k ih => simp only [Comp.inR]; exact Alike.adv hc fun y => ih y
  | coin d k ih => exact Alike.coin hc ih
/-- Each program above has a counterpart below. -/
theorem exists_alike (T : Hi Pt Pb L X O A C α) : ∃ T', Alike c V adm R Eq T T' := by
  induction T with
  | ret x => exact ⟨_, .ret rfl⟩
  | coin d k ih => exact ⟨.coin d fun b => choose (ih b), Alike.coin hc fun b => choose_spec (ih b)⟩
  | ask q k ih =>
    have hon : ∀ q q', (narrow V adm).hon () q = ((call q').map fun a => (V.up a, ())) → ∃ T', Alike c V adm R Eq (.ask (.inl q) k) T' :=
      fun q q' e => ⟨.ask (.inl q') fun y => match y with | .inl y => choose (ih (.inl (V.up y))) | .inr _ => Prog.fail,
        Alike.hon hc e fun y => choose_spec (ih _)⟩
    rcases q with (_ | ⟨i, r⟩ | _) | e | a
    · exact hon _ _ rfl
    · by_cases a : adm r.G r.fn
      · exact hon _ _ (if_pos a)
      · exact ⟨_, .refused a (choose_spec (ih _))⟩
    · exact hon _ _ rfl
    · exact e.elim
    · exact ⟨.ask (.inr a) fun y => match y with | .inr y => choose (ih (.inr (.inr y))) | .inl _ => Prog.fail,
        Alike.adv hc fun y => choose_spec (ih _)⟩
theorem Alike.out {T T'} (h : Alike c V adm R ρ T T') {g g'} (w : ∀ a a', ρ a a' → c (g' a') (g a)) :
    c ((T'.out R.sys).E g') ((T.out ((narrow V adm).on R).sys).E g) := by
  rw [E_out, E_out, show ((narrow V adm).on R).sys.init.E _ = _ from E_map _ _ _]
  exact hc _ _ _ fun s => h s _ _ fun a a' _ x => w a a' x

end Frm.Pub
