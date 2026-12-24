import Moulin.QDef
import Moulin.JUnboxA
import Model.QM.Bridge
/-! Tools: reading a table, budgets, and one call in superposition as three steps. -/
namespace Threshold.Moulin.Two
open Skel Skel.Prog Skel.Dist Skel.Q E2E E2E.RO Fields MM Classical Orc

theorem gives_readAll {X Z : Type} [DecidableEq X] (O : X → Z) (y0 : Z) (l : List X) : Gives O (readAll y0 l) (Br.rd y0 O l) := by
  induction l with
  | nil => exact rfl
  | cons x l ih => exact ih.map _
theorem born_budget {X Z Q A α : Type} [DecidableEq X] {R : Reg X Z} {c : Q → Nat} {cq n : Nat} (h : X → Z) {T : QP R Q A α}
    (hT : T.Budget c cq n) (v : R.V) : Prog.Budget c (T.born h v) n := by
  induction T generalizing n v with
  | ret x => trivial
  | ask q k ih => exact ⟨hT.1, fun a => ih a (hT.2 a) v⟩
  | coin d k ih => exact fun b hb => ih b (hT b hb) v
  | meas I k ih => exact fun o _ => ih o (hT o) _
  | qry u k ih => exact (ih hT.2 _).mono (Nat.sub_le _ _)
theorem born_map {X Z Q A α β : Type} [DecidableEq X] {R : Reg X Z} (h : X → Z) (T : QP R Q A α) (f : α → β) (v : R.V) :
    (T.map f).born h v = (T.born h v).map f := QP.born_bind_ofProg h T (fun x => .ret (f x)) v

/-- The points e x of the oracle on Pt, read by φ. -/
def askBy {X Z : Type} (e : X → Pt) (φ : Big → Z) (x : X) : PP Z := .ask (e x) fun b => .ret (φ b)
/-- τ is the part of t on the points e x, and t is t₀ elsewhere. -/
def Part {X Z : Type} [DecidableEq X] (e : X → Pt) (φ : Big → Z) (t₀ t : Table Pt Big) (τ : Table X Z) : Prop :=
  (∀ x, look τ x = (look t (e x)).map φ) ∧ ∀ z, (∀ x, e x ≠ z) → look t z = look t₀ z
theorem read_sm {X Z α : Type} [DecidableEq X] {u : List Z} {e : X → Pt} (he : ∀ x x', e x = e x' → x = x') {φ : Big → Z}
    (hφ : ∀ g : Z → Rat, (unif (univ Big)).E (fun a => g (φ a)) = (unif u).E g) {t₀ : Table Pt Big} {f : α × Table Pt Big → Rat}
    {f' : α × Table X Z → Rat} (hf : ∀ a t τ, Part e φ t₀ t τ → f (a, t) = f' (a, τ)) (P : Prog X Z α) :
    ∀ t τ, Part e φ t₀ t τ → ((onto (askBy e φ) P).run (lazy (univ Big)) t).E f = (P.run (lazy u) τ).E f' := by
  induction P with
  | ret a => intro t τ h; simp only [onto, Prog.run, E_pure]; exact hf a t τ h
  | coin d k ih => intro t τ h; simp only [onto, Prog.run, E_bind]; exact E_congr _ fun b => ih b t τ h
  | ask x k ih =>
    intro t τ h
    simp only [onto, askBy, Prog.bind, Prog.run, E_bind]
    refine lazy_pair hφ (h.1 x) (fun a _ _ => ih _ t τ h) fun _ a => ih _ _ _ ⟨fun z => ?_, fun z hz => ?_⟩
    · by_cases c : x = z
      · subst c; simp only [look, if_true, Option.map_some]
      · have c' : ¬ e x = e z := fun m => c (he _ _ m)
        simp only [look, c, c', if_false]; exact h.1 z
    · simp only [look, hz x, if_false]; exact h.2 z hz

section budgets
variable {R : S2.Reg' K} {Q A α β : Type} {c : Q → Nat} {a b : Nat}
theorem mono2 {T : QP2 R Q A α} {n m : Nat} (h : T.Budget c a b n) (hnm : n ≤ m) : T.Budget c a b m := by
  induction T generalizing n m with
  | ret x => trivial
  | ask q k ih => exact ⟨Nat.le_trans h.1 hnm, fun x => ih x (h.2 x) (by omega)⟩
  | coin d k ih => exact fun x hx => ih x (h x hx) hnm
  | meas I k ih => exact fun o => ih o (h o) hnm
  | qry u k ih => exact ⟨Nat.le_trans h.1 hnm, ih h.2 (by omega)⟩
  | qry' u k ih => exact ⟨Nat.le_trans h.1 hnm, ih h.2 (by omega)⟩
theorem before_budget {P : Prog Q A α} {f : α → QP2 R Q A β} {n m : Nat} (h : P.Budget c n) (hf : ∀ x, (f x).Budget c a b m) :
    (before P f).Budget c a b (n + m) := by
  induction P generalizing n with
  | ret x => exact mono2 (hf x) (Nat.le_add_left ..)
  | ask q k ih =>
    have := h.1
    exact ⟨by omega, fun x => mono2 (ih x (h.2 x)) (by omega)⟩
  | coin d k ih => exact fun x hx => ih x (h x hx)
theorem fix_before (h : Bytes → Y) (P : Prog Q A α) (f : α → QP2 R Q A β) :
    (before P f).fixFst h = (QP.ofProg P).bind fun x => (f x).fixFst h := by
  induction P with
  | ret x => rfl
  | ask q k ih => exact congrArg (QP.ask q) (funext ih)
  | coin d k ih => exact congrArg (QP.coin d) (funext ih)
end budgets

variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop} {W : Num → Com} {U : Setup} {E : Env} {pad : Orc.Pad}
  {G : Reg XQ Y}
theorem redQ_budget {c : RCmd K → Nat} {c' : Cmd XQ → Nat} {a b m : Nat} (hm : a + b ≤ m)
    (hc : ∀ s q, (red code room W U E pad s q).Budget c (c' q)) {A : QAdv G} {n : Nat} (h : A.Budget c' m n) (s : Shadow) :
    (redQ code room W U E pad A s).Budget c a b n := by
  induction A generalizing n s with
  | ret o => trivial
  | ask q k ih =>
    have := h.1
    exact mono2 (before_budget (hc s q) fun r => ih r.1 (h.2 r.1) r.2) (by omega)
  | coin d k ih => exact fun x hx => ih x (h x hx) s
  | meas I k ih => exact fun o => ih o (h o) s
  | qry u k ih =>
    have := h.1
    exact fun _ => ⟨by omega, by omega, mono2 (ih h.2 s) (by omega)⟩

/-- The tables h of H and g of the model give the table t of the three functions on the points of G. -/
structure Fits (E : Env) (pad : Orc.Pad) (G : Reg XQ Y) (h : Bytes → Y) (g : RCall → Big) (t : XQ → Y) : Prop where
  env : ∀ b, Known (G.pt b) → Orc.known E pad (G.pt b) = some (t (G.pt b))
  hash : ∀ b, ¬ Known (G.pt b) → IsH (G.pt b) → h ((reg2 G).pt b) = t (G.pt b)
  ro : ∀ b, ¬ Known (G.pt b) → ¬ IsH (G.pt b) → (route (G.pt b)).2 (g ((reg2 G).pt' b)) = t (G.pt b)
theorem unknown {p : XQ} (h : ¬ Known p) : Orc.known E pad p = none :=
  Option.not_isSome_iff_eq_none.1 fun c => h ⟨E, pad, c⟩
theorem route_h {p : XQ} {x : Bytes} (h : (route p).1 = .h x) : (route p).2 = Big.y := by
  unfold route at h ⊢
  split
  · rfl
  · next n =>
    rw [if_neg n] at h
    split at h <;> cases h
theorem route_ro {p : XQ} (h : ¬ IsH p) : ∃ c, (route p).1 = .ro c := by
  unfold IsH route at h
  unfold route
  split
  · next c => rw [if_pos c] at h; exact absurd ⟨_, rfl⟩ h
  · split <;> exact ⟨_, rfl⟩
theorem fits (Ω : Pt → Big) : Fits E pad G (Br.rd (reg2 G).y0 (fun x => (Ω (.h x)).y) (reg2 G).toReg.pts)
    (Br.rd (reg2 G).snd.y0 (fun c => Ω (.ro c)) (reg2 G).snd.pts) (Br.rd G.y0 (oracleOf Ω E pad) G.pts) where
  env b k := by
    obtain ⟨E', pad', k⟩ := k
    obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 ((known_iff E pad _).2 ((known_iff E' pad' _).1 k))
    have m : G.pt b ∈ G.pts := List.mem_map.2 ⟨b, G.all b, rfl⟩
    rw [Br.rd_mem _ _ m, oracleOf, answer_inl _ _ _ e, e]; rfl
  hash b k i := by
    obtain ⟨x, i⟩ := i
    have m : G.pt b ∈ G.pts := List.mem_map.2 ⟨b, G.all b, rfl⟩
    have m' : (reg2 G).pt b ∈ (reg2 G).toReg.pts := List.mem_map.2 ⟨b, G.all b, rfl⟩
    have e : (reg2 G).pt b = x := by show (match (route (G.pt b)).1 with | .h x => x | _ => []) = x; rw [i]
    refine (Br.rd_mem _ _ m').trans ((congrArg (fun x => (Ω (.h x)).y) e).trans ?_)
    rw [Br.rd_mem _ _ m, oracleOf, answer, unknown k]
    show _ = (route (G.pt b)).2 (Ω (route (G.pt b)).1)
    rw [route_h i, i]
  ro b k i := by
    obtain ⟨c, i⟩ := route_ro i
    have m : G.pt b ∈ G.pts := List.mem_map.2 ⟨b, G.all b, rfl⟩
    have m' : (reg2 G).pt' b ∈ (reg2 G).snd.pts := List.mem_map.2 ⟨b, G.all b, rfl⟩
    have e : (reg2 G).pt' b = c := by show (match (route (G.pt b)).1 with | .ro c => c | _ => junk (G.pt b)) = c; rw [i]
    refine (congrArg (route (G.pt b)).2 ((Br.rd_mem _ _ m').trans (congrArg (fun c => Ω (.ro c)) e))).trans ?_
    rw [Br.rd_mem _ _ m, oracleOf, answer, unknown k]
    show _ = (route (G.pt b)).2 (Ω (route (G.pt b)).1)
    rw [i]
/-- The registers on which E and pad act. -/
def envReg (G : Reg XQ Y) : Reg XQ (Option Y) := ⟨G.B, G.uB, G.nodup, G.all, G.b0, none, G.pt, fun (y : Option Y) b => y.elim b (G.act · b),
  fun y b => by cases y <;> simp [G.act_act], fun y b => by cases y <;> simp [G.pt_act]⟩
theorem three {h : Bytes → Y} {g : RCall → Big} {t : XQ → Y} (F : Fits E pad G h g t) (v : G.V) :
    (reg2 G).snd.orc g ((reg2 G).toReg.orc h ((envReg G).orc (Orc.known E pad) v)) = G.orc t v := by
  let A₀ : G.B → G.B := fun b => (Orc.known E pad (G.pt b)).elim b (G.act · b)
  let A₁ : G.B → G.B := fun b => if IsH (G.pt b) ∧ ¬ Known (G.pt b) then G.act (h ((reg2 G).pt b)) b else b
  let A₂ : G.B → G.B := fun b => if ¬ IsH (G.pt b) ∧ ¬ Known (G.pt b) then G.act ((route (G.pt b)).2 (g ((reg2 G).pt' b))) b else b
  suffices e : ∀ b : G.B, A₀ (A₁ (A₂ b)) = G.act (t (G.pt b)) b from funext fun b => congrArg v (e b)
  intro b
  by_cases k : Known (G.pt b)
  · have h2 : A₂ b = b := if_neg fun c => c.2 k
    have h1 : A₁ b = b := if_neg fun c => c.2 k
    rw [h2, h1]
    exact congrArg (fun y : Option Y => y.elim b (G.act · b)) (F.env b k)
  · have h0 : ∀ y, A₀ (G.act y b) = G.act y b := fun y =>
      congrArg (fun z : Option Y => z.elim (G.act y b) (G.act · (G.act y b))) ((congrArg (Orc.known E pad) (G.pt_act y b)).trans (unknown k))
    by_cases i : IsH (G.pt b)
    · have h2 : A₂ b = b := if_neg fun c => c.1 i
      have h1 : A₁ b = G.act (t (G.pt b)) b := (if_pos ⟨i, k⟩).trans (congrArg (G.act · b) (F.hash b k i))
      rw [h2, h1, h0]
    · have h2 : A₂ b = G.act (t (G.pt b)) b := (if_pos ⟨i, k⟩).trans (congrArg (G.act · b) (F.ro b k i))
      have h1 : ∀ y, A₁ (G.act y b) = G.act y b := fun y => if_neg fun c => i (G.pt_act y b ▸ c.1)
      rw [h2, h1, h0]

/-- On tables that fit, the reduction round A is the reduction on the meaning of A. -/
theorem born_red {h : Bytes → Y} {g : RCall → Big} {t : XQ → Y} (F : Fits E pad G h g t) {σ : Type} (st : Step σ (RCmd K) (RAns K))
    (Φ : (Key × Bytes × Bytes) × σ → Rat) (A : QAdv G) (hA : Plain A) : ∀ (s : Shadow) (x : σ) (v : G.V),
    G.nrm v * ((((redQ code room W U E pad A s).fixFst h).born g v).run st x).E Φ =
      G.nrm v * ((((A.born t v).via (red code room W U E pad) s).map fun r => forgery r.1 r.2).run st x).E Φ := by
  induction A with
  | ret o => intro s x v; rfl
  | ask c k ih =>
    intro s x v
    have e : ((redQ code room W U E pad (.ask c k) s).fixFst h).born g v =
        (red code room W U E pad s c).bind fun r => ((redQ code room W U E pad (k r.1) r.2).fixFst h).born g v :=
      (congrArg (fun T : QP (reg2 G).snd _ _ _ => T.born g v) (fix_before h _ _)).trans (QP.born_ofProg_bind (R := (reg2 G).snd) g _ _ v)
    refine (congrArg (fun P : RC _ => G.nrm v * (P.run st x).E Φ) e).trans ?_
    rw [QP.born, Prog.via, bind_map', E_run_bind, E_run_bind, ← E_mul_left, ← E_mul_left]
    exact E_congr _ fun r => ih r.1.1 (hA _) r.1.2 r.2 v
  | coin d k ih =>
    intro s x v
    show G.nrm v * (d.bind _).E Φ = G.nrm v * (d.bind _).E Φ
    rw [E_bind, E_bind, ← E_mul_left, ← E_mul_left]
    exact E_congr _ fun b => ih b (hA b) s x v
  | meas I k ih =>
    intro s x v
    show G.nrm v * ((I.law v).bind _).E Φ = G.nrm v * ((I.law v).bind _).E Φ
    rw [E_bind, E_bind, I.E_law, I.E_law]
    exact Skel.lsum_congr fun o _ => ih o (hA o) s x _
  | qry u k ih =>
    intro s x v
    obtain ⟨rfl, hk⟩ := hA
    let I₀ : Ins G Unit := ⟨[()], fun _ => (envReg G).permM (Orc.known E pad), ((envReg G).perm (Orc.known E pad)).le⟩
    let I₁ : Ins G Unit := ⟨[()], fun _ => (reg2 G).toReg.permM (Q.over [] h), ((reg2 G).toReg.perm (Q.over [] h)).le⟩
    have e₀ : G.app (I₀.M ()) v = (envReg G).orc (Orc.known E pad) v := (envReg G).app_permM _ v
    have e₁ : ∀ w : G.V, G.app (I₁.M ()) w = (reg2 G).toReg.orc h w := fun w => (reg2 G).toReg.app_permM _ w
    have l₀ : ∀ f, G.nrm v * (I₀.law v).E f = G.nrm (G.app (I₀.M ()) v) * f () := fun f => (I₀.E_law v f).trans (Rat.add_zero _)
    have l₁ : ∀ w f, G.nrm w * (I₁.law w).E f = G.nrm (G.app (I₁.M ()) w) * f () := fun w f => (I₁.E_law w f).trans (Rat.add_zero _)
    have e₂ := (e₁ _).trans (congrArg ((reg2 G).toReg.orc h) e₀)
    have n : G.nrm (G.app (I₁.M ()) (G.app (I₀.M ()) v)) = G.nrm (G.orc t v) := (congrArg G.nrm e₂).trans
      ((((reg2 G).toReg.nrm_orc h _).trans ((envReg G).nrm_orc _ v)).trans (G.nrm_orc t v).symm)
    have e : (reg2 G).snd.orc g (G.app (I₁.M ()) (G.app (I₀.M ()) v)) = G.orc t v :=
      (congrArg ((reg2 G).snd.orc g) e₂).trans (three F v)
    show G.nrm v * ((I₀.law v).bind fun o => (Prog.coin (I₁.law (G.app (I₀.M o) v)) fun o' =>
      ((redQ code room W U E pad k s).fixFst h).born g ((reg2 G).snd.orc g (G.app (I₁.M o') (G.app (I₀.M o) v)))).run st x).E Φ =
      G.nrm v * ((((k.born t (G.orc t v)).via (red code room W U E pad) s).map fun r => forgery r.1 r.2).run st x).E Φ
    rw [E_bind, l₀, Prog.run, E_bind, l₁, n]
    exact (congrArg (fun z => G.nrm (G.orc t v) * ((((redQ code room W U E pad k s).fixFst h).born g z).run st x).E Φ) e).trans
      ((ih hk s x (G.orc t v)).trans (congrArg (· * _) (G.nrm_orc t v)))
end Threshold.Moulin.Two
