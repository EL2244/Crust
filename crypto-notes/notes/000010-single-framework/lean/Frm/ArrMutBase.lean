import Frm.ArrMain
namespace Frm.Arr.Mut
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt In Sl X O Z ι : Type}

section avg
variable {Q A σ α : Type}
/-- All calls of the program lie in ok. -/
def Only (ok : Q → Prop) : Prog Q A α → Prop
  | .ret _ => True
  | .ask q k => ok q ∧ ∀ a, Only ok (k a)
  | .coin _ k => ∀ b, Only ok (k b)
theorem Only.bind {β : Type} {ok : Q → Prop} {T : Prog Q A α} {f : α → Prog Q A β} (h : Only ok T) (hf : ∀ x, Only ok (f x)) :
    Only ok (T.bind f) := by
  induction T with
  | ret x => exact hf x
  | ask q k ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩
  | coin d k ih => exact fun b => ih b (h b)
theorem Only.via {Q' A' τ : Type} {ok : Q → Prop} {ok' : Q' → Prop} {impl : τ → Q → Prog Q' A' (A × τ)}
    (hi : ∀ t q, ok q → Only ok' (impl t q)) {T : Prog Q A α} (h : Only ok T) (t : τ) : Only ok' (T.via impl t) := by
  induction T generalizing t with
  | ret x => trivial
  | ask q k ih => exact (hi t q h.1).bind fun r => ih r.1 (h.2 _) r.2
  | coin d k ih => exact fun b => ih b (h b) t
theorem only_inR {Q₂ A₂ : Type} {ok : Q₂ → Prop} (T : Prog Q A α) : Only (Sum.elim ok any) (inR (Q := Q₂) (A := A₂) T) := by
  induction T with
  | ret x => trivial
  | ask q k ih => simp only [inR]; exact ⟨trivial, fun a => by cases a; exact fun b => b.elim; exact ih _⟩
  | coin d k ih => exact ih
theorem avg {st : Step σ Q A} {d : Dist ι} {c : Rat} (hc : 0 ≤ c) {ok : Q → Prop} {V : σ → Rat} {Fam : (ι → σ) → Prop}
    (h0 : ∀ s, Fam s → d.E (fun x => V (s x)) ≤ c)
    (hs : ∀ s q, Fam s → ok q → ∃ a s', (∀ x G, (st (s x) q).E G = G (a, s' x)) ∧
      (Fam s' ∨ ∀ T : Prog Q A α, Only ok T → d.E (fun x => (T.run st (s' x)).E fun r => V r.2) ≤ c))
    (T : Prog Q A α) (h : Only ok T) (s) (hf : Fam s) : d.E (fun x => (T.run st (s x)).E fun r => V r.2) ≤ c := by
  induction T generalizing s with
  | ret x => simp only [E_ret]; exact h0 s hf
  | ask q k ih =>
    obtain ⟨a, s', e, f⟩ := hs s q hf h.1
    simp only [E_ask, e]
    exact f.elim (ih a (h.2 a) s') fun f => f _ (h.2 a)
  | coin e k ih => simp only [E_coin]; rw [E_comm]; exact E_le_const _ hc fun b _ => ih b (h b) s hf
theorem stays {st : Step σ Q A} {I : σ → Prop} (hs : ∀ s q, I s → ∃ a s', (∀ G, (st s q).E G = G (a, s')) ∧ I s') {V : σ → Rat}
    {c : Rat} (hc : 0 ≤ c) (hV : ∀ s, I s → V s ≤ c) (T : Prog Q A α) (s) (h : I s) : (T.run st s).E (fun r => V r.2) ≤ c := by
  induction T generalizing s with
  | ret x => rw [E_ret]; exact hV s h
  | ask q k ih => obtain ⟨a, s', e, i⟩ := hs s q h; rw [E_ask, e]; exact ih a s' i
  | coin e k ih => rw [E_coin]; exact E_le_const _ hc fun b _ => ih b s h
end avg
theorem sim_run {H B A C A' C' α : Type} (σ : Simu A' C' A C) (I : Res H B A C) {ok : H → Prop} {T : Prog (H ⊕ A') (B ⊕ C') α}
    (hT : Only (Sum.elim ok any) T) (t : σ.τ) : ∃ T' : Prog (H ⊕ A) (B ⊕ C) (α × σ.τ), Only (Sum.elim ok any) T' ∧ ∀ s F,
      (T.run (σ.on I).sys.step (t, s)).E F = (T'.run I.sys.step s).E fun r => F (r.1.1, (r.1.2, r.2)) := by
  let impl : σ.τ → H ⊕ A' → Prog (H ⊕ A) (B ⊕ C) ((B ⊕ C') × σ.τ) := fun t q => match q with
    | .inl h => (inL (call h)).map fun b => (.inl b, t)
    | .inr a => (inR (σ.step t a)).map fun r => (.inr r.1, r.2)
  refine ⟨T.via impl t, Only.via (fun t q k => ?_) hT _, fun s F => ?_⟩
  · cases q with
    | inl q =>
      refine Only.bind (T := inL (call q)) ?_ fun _ => trivial
      simp only [call, inL]; exact ⟨k, fun a => by cases a; trivial; exact fun b => b.elim⟩
    | inr q => exact (only_inR _).bind fun _ => trivial
  · rw [E_run_via impl I.sys.step T t s F]
    refine run_congr (fun ⟨t, s⟩ q F => ?_) T _ F
    rcases q with h | a <;> simp only [E_map, E_wrap, E_run_map, impl]
    · exact (call_inL I _ _ _).symm
    · exact (run_inR I _ _ _).symm

noncomputable def rd (val : Z → Nat → X) (s : Z × Option Z) (g : Nat) : Option (Unit × X) :=
  if g = 0 ∧ s.2 ≠ some s.1 then none else some ((), val s.1 g)
/-- **A source that hides a value** x, drawn from d. Record g holds val x g. The adversary has one guess, and record 0 can be read
only after a right guess. -/
noncomputable def vault (Pt : Type) (d : Dist Z) (val : Z → Nat → X) : Src Pt Unit X Z Unit where
  σ := Z × Option Z
  init := d.map (·, none)
  hon s q := .pure (rd val s q.2, s)
  adv s v := .pure ((), (s.1, s.2.or (some v)))
/-- A program on fixed records and a fixed set, with no call of H. -/
def prog (once : Bool) (G : List Nat) (W : List Pt) (nx : In → List O → Option ((Nat → X) → O)) (o0 : O) :
    Prg Pt Unit In Unit X O Empty Empty := ⟨once, fun _ => G, fun _ _ => some W, fun _ _ m vs => .ret (nx m vs), o0⟩
/-- After the attack T, ask party i for its key and return whether it got one. -/
def check {A C : Type} (i : Pt) (T : Prog (SH Pt In Empty ⊕ A) (SB Unit Empty ⊕ C) Unit) :
    Prog (SH Pt In Empty ⊕ A) (SB Unit Empty ⊕ C) Bool :=
  T.bind fun _ => .ask (.inl (.key i)) fun a => .ret (match a with | .inl (.key (some _)) => true | _ => false)
theorem E_check {A C ρ : Type} (st : Step ρ (SH Pt In Empty ⊕ A) (SB Unit Empty ⊕ C)) (i : Pt) (T s) :
    ((check i T).run st s).E (fun r => ind r.1) = (T.run st s).E fun r => (st r.2 (.inl (.key i))).E fun x =>
      ind (match x.1 with | .inl (.key (some _)) => true | _ => false) := by
  simp only [check, E_run_bind, E_ask, E_ret]
/-- The honest calls of an attack: approvals in L. -/
def okH (L : List (Appr Pt In)) : SH Pt In Empty → Prop | .approve a => a ∈ L | _ => True

theorem check_le {A C A' C' : Type} {L c} (σ : Simu A' C' A C) (I : Res (SH Pt In Empty) (SB Unit Empty) A C) (i : Pt) (V : I.σ → Rat)
    (hV : ∀ s, (I.hon s (.key i)).E (fun x => ind (match x.1 with | .key (some _) => true | _ => false)) ≤ V s)
    (hI : ∀ T' : Prog _ _ (Unit × σ.τ), Only (Sum.elim (okH L) any) T' → I.init.E (fun s => (T'.run I.sys.step s).E fun r => V r.2) ≤ c)
    {T} (hT : Only (Sum.elim (okH L) any) T) : ((check i T).out (σ.on I).sys).E ind ≤ c := by
  obtain ⟨T', o, e⟩ := sim_run σ I hT σ.t0
  rw [E_out, E_map]
  refine Rat.le_trans (E_mono _ fun s => ?_) (hI _ o)
  rw [E_check, e]
  refine E_mono _ fun r => ?_
  rw [Std.sim_hon]
  exact Rat.le_trans (le_of_eq' (E_congr _ fun x => by rcases x with ⟨_ | _ | _ | _, _⟩ <;> rfl)) (hV r.2)

abbrev St (Pt In X O Z : Type) := ESt Pt Unit In Unit X O × ((Z × Option Z) × Table Empty Empty)
abbrev IQ (Pt In Z : Type) := SH Pt In Empty ⊕ IA Pt In Unit Empty Z
abbrev IB (Pt In O : Type) := SB Unit Empty ⊕ IC Pt Unit In O Empty Unit
section ideal
variable (once : Bool) (G : List Nat) (W : List Pt) (nx : In → List O → Option ((Nat → X) → O)) (o0 : O) (P : Pol Pt) (x0 : X)
  (d : Dist Z) (val : Z → Nat → X)
noncomputable def stI : Step (St Pt In X O Z) (IQ Pt In Z) (IB Pt In O) := (ideal (prog once G W nx o0) P x0 [] (vault Pt d val)).sys.step
noncomputable def won (s : St Pt In X O Z) : Rat := ind (decide (s.2.1.2 = some s.2.1.1))
variable (e : ESt Pt Unit In Unit X O) (s : Z × Option Z) (τ : Table Empty Empty)
theorem i_appr (a F) : (stI once G W nx o0 P x0 d val (e, s, τ) (.inl (.approve a))).E F =
    F (.inl .unit, ({ e with appr := a :: e.appr }, s, τ)) := (E_map _ _ _).trans (Sum.idH_appr (vault Pt d val) [] e a _ _)
theorem i_key (i F) : (stI once G W nx o0 P x0 d val (e, s, τ) (.inl (.key i))).E F =
    F (.inl (.key (Sum.after e.c 0 (rd val s 0)).1), ({ e with c := (Sum.after e.c 0 (rd val s 0)).2 }, s, τ)) :=
  (E_map _ _ _).trans ((Sum.idH_key (vault Pt d val) [] e s τ i _).trans (E_pure _ _))
theorem i_hold (i g F) : (stI once G W nx o0 P x0 d val (e, s, τ) (.inr (.inl (.hold i g)))).E F =
    F (.inr (.inl (.pub (Sum.after e.c g (rd val s g)).1)), (Sum.heldE e i g (rd val s g), s, τ)) :=
  (E_map _ _ _).trans ((Sum.idl_hold (vault Pt d val) [] e s τ i g _).trans (E_pure _ _))
theorem i_net (q F) : (stI once G W nx o0 P x0 d val (e, s, τ) (.inr (.inl q))).E F =
    ((Sum.exN (prog once G W nx o0) P x0 e q).run (Sum.low (vault Pt d val) []) (s, τ)).E fun r => F (.inr (.inl r.1.1), (r.1.2, r.2)) :=
  (E_map _ _ _).trans (Sum.idl_net (vault Pt d val) [] e (s, τ) q _)
theorem i_guess (v F) : (stI once G W nx o0 P x0 d val (e, s, τ) (.inr (.inr (.inl v)))).E F =
    F (.inr (.inr (.inl ())), (e, (s.1, s.2.or (some v)), τ)) :=
  (E_map _ _ _).trans ((E_map _ _ _).trans ((E_map _ _ _).trans (E_pure _ _)))
theorem i_opn (m F) : (stI once G W nx o0 P x0 d val (e, s, τ) (.inr (.inl (.opn () m)))).E F =
    match e.ph ((prog once G W nx o0).name () m), pubs e.c G with
    | some (m', vs), some _ => (match nx m' vs with
      | some φ => F (.inr (.inl (.val (some (φ (e.c.val x0))))),
          ({ e with ph := put e.ph ((prog once G W nx o0).name () m) (some (m', vs ++ [φ (e.c.val x0)])) }, s, τ))
      | none => F (.inr (.inl (.val none)), (e, s, τ)))
    | _, _ => F (.inr (.inl (.val none)), (e, s, τ)) := by
  rw [i_net]; simp only [Sum.exN, exec, show (prog once G W nx o0).G () = G from rfl]
  split
  · next m' vs p a b =>
    simp only [a, b, show (prog once G W nx o0).next () p m' vs = .ret (nx m' vs) from rfl, HP.prog, inR, E_run_map, E_ret]
    cases nx m' vs <;> rfl
  · next h => rw [E_ret]; split
              · next a b => exact (h _ _ _ a b).elim
              · rfl
theorem after_guess {α : Type} (T : Prog (IQ Pt In Z) (IB Pt In O) α) (x v : Z) :
    (T.run (stI once G W nx o0 P x0 d val) (e, (x, some v), τ)).E (fun r => won r.2) ≤ ind (decide (v = x)) := by
  refine stays (I := fun t => t.2.1 = (x, some v)) (fun ⟨e, s, τ⟩ q h => ?_) (ind_nonneg _) (fun t h => by simp [won, h]) T _ rfl
  rcases q with (q | q | i) | (_ | ⟨i, g⟩ | ⟨⟨⟩, m⟩ | ⟨⟨⟩, m⟩) | v | q
  · exact q.elim
  · exact ⟨_, _, i_appr _ _ _ _ _ _ _ _ _ _ _ _ _, h⟩
  · exact ⟨_, _, i_key _ _ _ _ _ _ _ _ _ _ _ _ _, h⟩
  · exact ⟨_, (e, s, τ), fun F => by rw [i_net]; exact E_ret _ _ _ _, h⟩
  · exact ⟨_, _, i_hold _ _ _ _ _ _ _ _ _ _ _ _ _ _, h⟩
  · simp only [i_net, Sum.exN, exec]; split <;> exact ⟨_, (_, s, τ), fun F => E_ret _ _ _ _, h⟩
  · simp only [i_opn]; split
    · split <;> exact ⟨_, (_, s, τ), fun F => rfl, h⟩
    · exact ⟨_, (_, s, τ), fun F => rfl, h⟩
  · exact ⟨_, _, i_guess _ _ _ _ _ _ _ _ _ _ _ _ _, by dsimp only at h ⊢; rw [h]; rfl⟩
  · exact q.elim
variable {nx P val} {d' : Dist ι} {emb : ι → Z} {c : Rat} {L : List (Appr Pt In)}
/-- The state in which the value is z and no guess has been made. -/
def fam (val : Z → Nat → X) (e : ESt Pt Unit In Unit Unit O) (z : Z) : St Pt In X O Z :=
  (⟨Sum.lift (fun z g _ => val z g) z e.c, e.appr, e.held, e.ph⟩, (z, none), [])
def Bound (L : List (Appr Pt In)) (d' : Dist ι) (emb : ι → Z) (c : Rat) (st : Step (St Pt In X O Z) (IQ Pt In Z) (IB Pt In O))
    (val : Z → Nat → X) (e : ESt Pt Unit In Unit Unit O) : Prop :=
  ∀ (α : Type) (T : Prog (IQ Pt In Z) (IB Pt In O) α), Only (Sum.elim (okH L) any) T →
    d'.E (fun x => (T.run st (fam val e (emb x))).E fun r => won r.2) ≤ c
structure Inv (L : List (Appr Pt In)) (Safe : In → List O → Prop) (Spent : Unit × Option In → Prop) (e : ESt Pt Unit In Unit Unit O) : Prop where
  appr : ∀ a ∈ e.appr, a ∈ L
  safe : ∀ n m vs, e.ph n = some (m, vs) → Safe m vs
  spent : ∀ n, Spent n → e.ph n ≠ none
theorem rd_fam (z : Z) (g : Nat) : rd val (z, none) g =
    (if g = 0 then none else some ((), ())).map fun x => (x.1, (fun z g (_ : Unit) => val z g) z g x.2) := by
  unfold rd; by_cases h : g = 0 <;> simp [h]
theorem val_fam {c : Cache Unit Unit} (z : Z) : ∀ {G p}, pubs c G = some p → ∀ g ∈ G,
    (Sum.lift (fun z g _ => val z g) z c).val x0 g = val z g
  | k :: l, p, h, g, m => by
    simp only [pubs] at h
    cases a : c k with
    | none => rw [a] at h; cases h
    | some y =>
      rcases List.mem_cons.1 m with rfl | m
      · simp [Cache.val, Sum.lift, a]
      · cases b : pubs c l with
        | none => rw [a, b] at h; cases h
        | some q => exact val_fam z b g m
theorem hidden (hc : ∀ v, d'.E (fun x => ind (decide (v = emb x))) ≤ c) (h0 : 0 ≤ c) {Safe Spent}
    (hn : ∀ m vs φ, Safe m vs → nx m vs = some φ → Rd G φ ∧ ∃ y, (∀ x, φ (val (emb x)) = y) ∧ Safe m (vs ++ [y]))
    (hb : ∀ e m, Inv L Safe Spent e → e.ph ((prog once G W nx o0).name () m) = none → P.Signed once e.appr m → Safe m [] ∨
      Bound L d' emb c (stI once G W nx o0 P x0 d val) val { e with ph := put e.ph ((prog once G W nx o0).name () m) (some (m, [])) })
    (e) (h : Inv L Safe Spent e) : Bound L d' emb c (stI once G W nx o0 P x0 d val) val e := fun α T hT => by
  refine avg h0 (Fam := fun s => ∃ e, Inv L Safe Spent e ∧ s = fun x => fam val e (emb x)) ?_ ?_ T hT _ ⟨e, h, rfl⟩
  · rintro _ ⟨e, -, rfl⟩; exact E_le_const _ h0 fun x _ => by simp [won, fam, h0]
  rintro _ q ⟨e, h, rfl⟩ ok
  have up : ∀ n m vs, Safe m vs → Inv L Safe Spent { e with ph := put e.ph n (some (m, vs)) } := fun n m vs k =>
    ⟨h.appr, fun n' m' vs' z => by
      by_cases w : n' = n
      · dsimp only at z; rw [w, put_self] at z; cases z; exact k
      · dsimp only at z; rw [put_ne _ _ w] at z; exact h.safe _ _ _ z, fun n' z => by
      by_cases w : n' = n
      · dsimp only; rw [w, put_self]; nofun
      · dsimp only; rw [put_ne _ _ w]; exact h.spent _ z⟩
  rcases q with (q | q | i) | (_ | ⟨i, g⟩ | ⟨⟨⟩, m⟩ | ⟨⟨⟩, m⟩) | v | q
  · exact q.elim
  · exact ⟨_, _, fun x F => i_appr .., .inl ⟨{ e with appr := q :: e.appr },
      ⟨fun a m => (List.mem_cons.1 m).elim (· ▸ ok) (h.appr a), h.safe, h.spent⟩, rfl⟩⟩
  · exact ⟨.inl (.key (Sum.after e.c 0 none).1), fun x => fam val e (emb x), fun x F => by
      simp only [fam, i_key, rd_fam, if_true, Option.map_none, Sum.after], .inl ⟨e, h, rfl⟩⟩
  · exact ⟨.inr (.inl (.appr e.appr)), _, fun x F => by simp only [fam, i_net]; exact E_ret _ _ _ _, .inl ⟨e, h, rfl⟩⟩
  · exact ⟨.inr (.inl (.pub (Sum.after e.c g (if g = 0 then none else some ((), ()))).1)),
      fun x => fam val (Sum.heldE e i g (if g = 0 then none else some ((), ()))) (emb x), fun x F => by
      simp only [fam, i_hold, rd_fam, Sum.heldE, Sum.after_lift], .inl ⟨Sum.heldE e i g _, ⟨h.appr, h.safe, h.spent⟩, rfl⟩⟩
  · have rd : ∀ x, (fam val e (emb x)).1.Ready (prog once G W nx o0) P () m ↔ Sum.Rdy (prog once G W nx o0) P e () m := fun x => by
      unfold ESt.Ready Sum.Rdy fam; simp only [Sum.pubs_lift]
    by_cases k : e.ph ((prog once G W nx o0).name () m) = none ∧ Sum.Rdy (prog once G W nx o0) P e () m
    · refine ⟨.inr (.inl (.bit true)), fun x => fam val { e with ph := put e.ph ((prog once G W nx o0).name () m) (some (m, [])) } (emb x),
        fun x F => ?_, ?_⟩
      · simp only [fam, i_net, Sum.exN, exec]; rw [if_pos ⟨k.1, (rd x).2 k.2⟩]; exact E_ret _ _ _ _
      · obtain ⟨_, _, -, -, sg, -⟩ := k.2
        exact (hb e m h k.1 sg).imp (fun z => ⟨_, up _ _ _ z, rfl⟩) fun z => z α
    · refine ⟨.inr (.inl (.bit false)), _, fun x F => ?_, .inl ⟨e, h, rfl⟩⟩
      simp only [fam, i_net, Sum.exN, exec]; rw [if_neg fun z => k ⟨z.1, (rd x).1 z.2⟩]; exact E_ret _ _ _ _
  · cases a : e.ph ((prog once G W nx o0).name () m) with
    | none => exact ⟨.inr (.inl (.val none)), _, fun x F => by simp only [fam, i_opn, a], .inl ⟨e, h, rfl⟩⟩
    | some y =>
      cases b : pubs e.c G with
      | none => exact ⟨.inr (.inl (.val none)), _, fun x F => by simp only [fam, i_opn, a, Sum.pubs_lift, b], .inl ⟨e, h, rfl⟩⟩
      | some p =>
        cases k : nx y.1 y.2 with
        | none => exact ⟨.inr (.inl (.val none)), _, fun x F => by simp only [fam, i_opn, a, Sum.pubs_lift, b, k], .inl ⟨e, h, rfl⟩⟩
        | some φ =>
          obtain ⟨r, z, hz, sf⟩ := hn _ _ φ (h.safe _ _ _ a) k
          exact ⟨.inr (.inl (.val (some z))), _, fun x F => by
            simp only [fam, i_opn, a, Sum.pubs_lift, b, k, r _ _ (val_fam x0 (emb x) b), hz],
            .inl ⟨_, up ((prog once G W nx o0).name () m) _ _ sf, rfl⟩⟩
  · exact ⟨_, _, fun x F => i_guess .., .inr fun T _ => Rat.le_trans (E_mono _ fun x => after_guess ..) (hc v)⟩
  · exact q.elim
/-- An attack that wins against R with probability p refutes each simulator with error below p − c. -/
theorem fails {A C : Type} {R : Res (SH Pt In Empty) (SB Unit Empty) A C} {σ δ p} (i : Pt) {T : Prog _ _ Unit}
    (hT : Only (Sum.elim (okH L) any) T) (hI : Bound L d id c (stI once G W nx o0 P x0 d val) val {})
    (hR : p ≤ ((check i T).out R.sys).E ind) (h : Realizes δ R σ (ideal (prog once G W nx o0) P x0 [] (vault Pt d val))) :
    p - c ≤ δ := by
  have k := h Bool (check i T) ind fun b => ⟨ind_nonneg b, ind_le_one b⟩
  have u := check_le σ (ideal (prog once G W nx o0) P x0 [] (vault Pt d val)) i won (fun ⟨e, s, τ⟩ => by
    refine Rat.le_trans (le_of_eq' ((Sum.idH_key (vault Pt d val) [] e s τ i _).trans (E_pure _ _))) ?_
    simp only [won, rd]
    by_cases w : s.2 = some s.1
    · simp only [w, decide_true, ind_true]; exact ind_le_one _
    · simp [w, Sum.after]) (fun T' o => Rat.le_trans (le_of_eq' ((E_map _ _ _).trans ((ora_init (vault Pt d val) [] _).trans
        (E_map (fun z => ((z, none) : Z × Option Z)) d _)))) (hI _ T' o)) hT
  grind
end ideal
theorem unif_guess {u : List Z} (hn : u.Nodup) (v : Z) : (unif u).E (fun x => ind (decide (v = x))) ≤ (u.length : Rat)⁻¹ := by
  rw [E_unif]
  have := Rat.mul_le_mul_of_nonneg_left (Mac.point_le hn v) (natInv_nonneg u.length)
  simpa only [Rat.mul_one, eq_comm] using this

section
open Lean.Grind
variable {K Pb Sl HX HY A C : Type} [CommRing K]
/-- Γ fits the configuration, and the system that it names on Sh[S] realizes the ideal execution with no error below c. -/
def Breaks [Mod K X] [Mod K O] (a : Arr) (w : World a) (E : Env a K X O) (Γ : Prg (Fin a.N) Pb In Sl X O HX HY) (uY : List HY)
    (S : Src (Fin a.N) Pb X A C) (G : a.form = .gated → Gate a K In Sl X O E.pad) (c : Rat) : Prop :=
  Fits a K (Lin K) Γ ∧ ∀ σ δ, Realizes δ (build a w E Γ uY S ((Lss.deal (sh a w E) (cor a w) 0).on S) (Simu.id _ _) G).R σ
    (ideal Γ (target a w) 0 uY S) → c ≤ δ
/-- The first value is 0. The second is 0 if the first was, and record 1 otherwise. -/
noncomputable def leak (_ : Unit) : List K → Option ((Nat → K) → K)
  | [] => some fun _ => 0
  | [y] => some fun v => if y = 0 then 0 else v 1
  | _ => none
theorem lin_zero {G} : Lin K G fun _ : Nat → K => (0 : K) :=
  ⟨fun _ _ r => by show (0 : K) = 0 + r * 0; grind, fun _ _ _ => rfl⟩
theorem lin_at {G g} (h : g ∈ G) : Lin K G fun v : Nat → K => v g := ⟨fun _ _ _ => rfl, fun _ _ e => e g h⟩
theorem leak_lin (m vs φ) (h : leak (K := K) m vs = some φ) : Lin K [1] φ := by
  match vs, h with
  | [], h => cases h; exact lin_zero
  | [y], h =>
    cases h; by_cases e : y = 0
    · simpa only [e, if_true] using lin_zero
    · simpa only [e, if_false] using lin_at (List.mem_singleton.2 rfl)
theorem leak_fits {a : Arr} (hd : a.cls.depthOne = false) (W) : Fits a K (Lin K) (prog (X := K) a.cls.once [1] W leak (0 : K)) :=
  ⟨rfl, fun h => absurd (hd.symm.trans h) nofun, fun _ _ m vs φ h => leak_lin m vs φ h, rfl⟩
/-- In the ideal execution of this program, a guess of the value is right with probability at most 1 / |u|. -/
theorem leak_hidden {u : List K} (hn : u.Nodup) (once W) (P : Pol Pt) (L) : Bound L (unif u) id (u.length : Rat)⁻¹
    (stI once [1] W leak 0 P 0 (unif u) fun x _ => x) (fun x _ => x) {} :=
  hidden once [1] W 0 0 (unif u) (Safe := fun _ vs => ∀ y ∈ vs, y = 0) (Spent := fun _ => False) (unif_guess hn) (natInv_nonneg _)
    (fun m vs φ s h => ⟨(leak_lin m vs φ h).reads, 0, fun x => by
      match vs, h, s with
      | [], h, _ => cases h; rfl
      | [y], h, s => cases h; exact if_pos (s y (List.mem_singleton.2 rfl)),
      fun y k => (List.mem_append.1 k).elim (s y) List.mem_singleton.1⟩)
    (fun _ _ _ _ _ => .inl nofun) _ ⟨nofun, nofun, nofun⟩
end

end Frm.Arr.Mut
