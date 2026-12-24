import Graupel.Proof.HideSpec
import Graupel.Proof.Signer.WGHideApart
import Graupel.Proof.Signer.WGHideTool
open Common.Hop Graupel.Proof.Hops.Keygen
noncomputable section
namespace Graupel.Proof.Hide
open Classical Function Graupel.Proof.Games Common Graupel.Proof.Hops.Keygen
open Common (Game Gains Layer onBelow)
open Common.Hop (Caller)
open Graupel.Proof.Hops (Tools)
open Graupel.Proof.Signer.W.Up.Hide (With route Once once_fresh on_route on_begin keyed_apart left left_route via_self once_map once_left)

theorem own_of_calls {Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} (L : Layer Unit R α I' R' α') (o : Q → Bool)
    (c : Q' ⊕ L.Z → Bool) (mark : Q → Bool) (first : ∀ i, Law.Calls c (L.first i) 0)
    (step : ∀ x s, ¬ o x → Law.Calls c (L.host x s) (mark x).toNat) (last : ∀ a s, Law.Calls c (L.last a s) 0)
    {B : Unit → Prog Q R α} {n : ℕ} (h : Law.Calls mark (B ()) n) : L.Own o c B n := by
  have mine (p : Prog Q R α) : ∀ s k, Law.Calls mark p k → L.Mine o c p s k := by
    induction p with
    | ret a => exact fun s k _ => Law.calls_mono (last a s) (Nat.zero_le _)
    | draw q f ih => exact fun s k u b hb => ih b s k (u b hb)
    | ask x f ih =>
      intro s k u; by_cases hx : o x = true
      · exact (if_pos hx).mpr fun r => ih r s k (Law.calls_mono (u.2 r) (Nat.sub_le ..))
      · exact (if_neg hx).mpr (Law.spends_of_calls (step x s hx) u.1 fun r m l => ih r.1 r.2 m (Law.calls_mono (u.2 _) l))
  exact fun i => Law.spends_of_calls (first i) (Nat.zero_le _) fun y m l => mine _ _ _ (Law.calls_mono h l)

variable (S : Setup)
def asking : (x : Call S) → List S.Name → With (Ora.Ans S) S.Name S.Stream (x.Reply × List S.Name)
  | .ora z, l => (·, l) <$> call (Sum.inl z)
  | .send n released, l => if n ∈ l then pure (none, l) else
      if released then (fun y => (some (some y.1, y.2), n :: l)) <$> left (drawn S n)
      else (fun y => (some (none, y), n :: l)) <$> call (Sum.inr n)
theorem asking_route (r : S.Name → X S S.Stream) : (fun x l => (asking S x l).via (route call r)) = serve S r := by
  funext x l
  rcases x with z | ⟨n, b⟩
  · rfl
  · simp only [asking, serve, Hops.Keygen.via_ite, Hop.via_map, left_route, Signer.W.Up.Hide.via_self, Hop.via_pure, Hops.Keygen.via_call, route]
theorem asking_once (x : Call S) (l : List S.Name) :
    Once id (asking S x l) (· ∈ l) fun r U => True ∧ ∀ h, U h → h ∈ r.2 := by
  rcases x with z | ⟨n, b⟩
  · exact fun _ => ⟨trivial, fun _ k => k⟩
  · simp only [asking]
    split
    · exact ⟨trivial, fun _ k => k⟩
    split
    · exact once_map (once_left (leaves_true _) _) fun _ _ e => ⟨trivial, fun _ k => List.mem_cons_of_mem _ (by simpa only [e.2] using k)⟩
    · exact ⟨‹_›, fun _ => ⟨trivial, fun _ k => k.elim (List.mem_cons_of_mem _) fun e => e ▸ List.mem_cons_self⟩⟩

abbrev Streams : S.Name → Type := fun _ => S.Stream
abbrev KCall := Keyed.Call Seed (Eq : S.Name → S.Name → Prop)
abbrev KReply : KCall S → Type := Keyed.Call.Reply (N := Seed) (Streams S) Eq
abbrev KCell := Keyed.Cell Seed S.Name S.Name
abbrev Wide : S.O ⊕ KCell S → Type := Two S.VO (Keyed.Cell.Ans (Streams S))
def toKeyed : (z : Ora S) → Prog (KCall S ⊕ S.O) (Two (KReply S) S.VO) (z.Ans S)
  | .inl z => .ask (.inr z) .ret
  | .inr c => .ask (.inl (.ask c.2 c.1)) .ret
def toEval (n : S.Name) : Prog (KCall S ⊕ S.O) (Two (KReply S) S.VO) S.Stream := .ask (.inl (.eval n n rfl)) .ret
def layer := atop S.νO (pure ()) (fun _ : Unit => ([] : List S.Name))
  (fun x s => (asking S x s).via (route (toKeyed S) (toEval S))) fun b _ => pure b
def spot (c : S.Name → KCell S) : Ora S ⊕ S.Name → S.O ⊕ KCell S
  | .inl (.inl z) => .inl z
  | .inl (.inr p) => .inr (.base p.2 p.1)
  | .inr n => .inr (c n)
theorem spot_inj {c : S.Name → KCell S} (inj : Injective c) (nb : ∀ w sd x, c w ≠ .base sd x) : Injective (spot S c) := by
  rintro ((_ | ⟨_, _⟩) | w) ((_ | ⟨_, _⟩) | w') e <;> simp only [spot, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at e ⊢
  all_goals first
    | exact e
    | exact inj e
    | exact absurd e (nb _ _ _)
    | exact absurd e.symm (nb _ _ _)
    | (cases e; rfl)
def seeds : (y : Ora S ⊕ S.Name) → Wide S (spot S .name y) → Two (Ora.Ans S) (fun _ => Seed) y
  | .inl (.inl _) | .inl (.inr _) | .inr _ => id
def owns : (y : Ora S ⊕ S.Name) → Wide S (spot S (fun n => .own n n) y) → Two (Ora.Ans S) (Streams S) y
  | .inl (.inl _) | .inl (.inr _) | .inr _ => id
def lateTo (y : Ora S ⊕ S.Name) : Prog (S.O ⊕ KCell S) (Wide S) (Two (Ora.Ans S) (Streams S) y) :=
  owns S y <$> call (spot S (fun n => .own n n) y)

variable {S} (tl : Tools) (B : Caller (Call.Reply S))
include tl
theorem early : (Keyed.early Eq fun _ => unif S.Stream).chance ((layer S).run B) = (real S).chance B := by
  have e := once_fresh (νW := fun _ => unif Seed) (cell := id) (post := fun n sd => (call (Sum.inr (n, sd)) : X S S.Stream))
    tl (Ora.law S) (fun _ _ e => e) [] (asking S) (fun b _ => pure b) (fun _ => True) (fun l n => n ∈ l) trivial
    (fun x l _ => asking_once S x l) B
  rw [asking_route] at e
  refine Eq.trans ?_ e
  rw [← on_route tl (ν' := laws S.νO (Keyed.Cell.law fun _ => unif S.Stream)) (spot S .name) (seeds S)
    (spot_inj S (fun _ _ e => by cases e; rfl) fun _ _ _ e => nomatch e)
    (by rintro ((_ | _) | w) <;> exact PMF.map_id _), ← on_begin]
  refine box_atop (fun _ _ => True) _ _ (fun _ => trivial) (fun x s t _ => ⟨?_, leaves_true _⟩)
    (fun a s t _ => ⟨rfl, leaves_true _⟩) B
  rw [Hops.Keygen.serve_via, Hops.Keygen.via_via]
  exact serve_fst (by rintro ((_ | _) | w) _ <;> rfl) _ _
theorem late : (Keyed.late Eq fun _ => unif S.Stream).chance ((layer S).run B) = (ideal S).chance B := by
  have e := once_fresh (νW := fun _ => unif S.Stream) (cell := id) (post := fun _ y => (.ret y : X S S.Stream))
    tl (Ora.law S) (fun _ _ e => e) [] (asking S) (fun b _ => pure b) (fun _ => True) (fun l n => n ∈ l) trivial
    (fun x l _ => asking_once S x l) B
  rw [asking_route] at e
  refine Eq.trans ?_ e
  rw [← on_route tl (ν' := laws S.νO (Keyed.Cell.law fun _ => unif S.Stream)) (spot S fun n => .own n n) (owns S)
    (spot_inj S (fun _ _ k => (Keyed.Cell.own.inj k).2) fun _ _ _ e => nomatch e)
    (by rintro ((_ | _) | w) <;> exact PMF.map_id _), ← on_begin]
  refine box_atop (fun _ t => t = []) _ _ (fun _ => rfl) ?_ (fun a s t _ => ⟨rfl, leaves_true _⟩) B
  rintro x s _ rfl
  rw [Hops.Keygen.serve_via, Hops.Keygen.via_via, Hops.Keygen.serve_still (e := lateTo S) (by rintro ((_ | _) | w) <;> rfl)]
  exact ⟨(Functor.map_map ..).trans ((id_map _).trans (congrArg (Prog.via · _) (funext (by rintro (_ | _) <;> rfl)))),
    leaves_map _ fun _ => rfl⟩
omit tl B
theorem card_seed : (Fintype.card Seed : ℝ) = 2 ^ 256 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num
def isAsk : KCall S → Bool | .ask .. => true | _ => false
theorem bound (tl : Tools) : Bound := fun S B v n hv hn => by
  have := Fintype.ofFinite S.Name
  have pro : (layer S).Profile Call.isOra isAsk fun k => max k 1 := fun x s k => by
    rcases x with (z | z) | _
    · exact ⟨toKeyed S (.inl z), rfl, fun _ => weigh_side _ (le_max_right ..)⟩
    · exact ⟨toKeyed S (.inr z), rfl, fun _ => weigh_below rfl (le_max_left ..)⟩
    · cases k
  have own : (layer S).Own Call.isOra (onBelow isAsk) B n := by
    refine own_of_calls (layer S) _ _ Call.releases (fun _ _ _ => trivial) (fun x s k => ?_) (fun _ _ => trivial) hn
    rcases x with z | ⟨m, b⟩
    · exact (k rfl).elim
    show Law.Calls _ ((asking S (.send m b) s).via _) b.toNat
    simp only [asking]
    split
    · trivial
    cases b
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact fun _ _ => ⟨le_rfl, fun _ => trivial⟩
  have pass := (tl.passes _ _ _ _ _ _ _ _ (layer S) _ _ _ pro).1 ⟨[]⟩ B v n own hv
  have := keyed_apart (fun _ => unif S.Stream) (fun _ _ _ a b => a.trans b.symm) ((layer S).run B) _
    (by convert pass using 2 with x; cases x <;> rfl)
  rw [early tl, late tl, card_seed] at this
  simpa [Gains.under, mass] using this
end Graupel.Proof.Hide
