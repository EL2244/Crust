import Sylvanite.Proof.Math.Tokens.HideRel
import Sylvanite.Proof.Math.Tokens.Pub
import Sylvanite.Proof.Math.Final.ClientTools
/-! The game `hideAdv` on the model, and its reduction to request privacy. -/
open ENNReal
namespace Sylvanite.Tok.Hide
open Final Final.Model Final.Scheme Client Pub Vault

variable {pd : ℕ → Bytes}

inductive MHQ (pd : ℕ → Bytes)
  | new (c₀ c₁ : Cfg pd) (wallet : ℕ)
  | start (n op : ℕ) (x : Bytes × Bytes) (now : ℕ)
  | step (n : ℕ) (ev : BEvent) (fault : Option Bool)

abbrev MHQ.Ans (Leak : Type) : MHQ pd → Type
  | .new .. => Bool
  | .start .. => Option BAction
  | .step .. => List Leak × Option BAction

def Adm (c₀ c₁ : Cfg pd) : Prop := ConfigOk c₀ ∧ ConfigOk c₁ ∧ CfgR False c₀ c₁

variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R} (U : ℕ)

open Classical in
noncomputable def hplain (k : Kind) (b : Bool) : ∀ q : MHQ pd, BWorld pd → Env M Leak (q.Ans Leak × BWorld pd)
  | .new c₀ c₁ w, s => if Adm c₀ c₁ then plain U k false (.new (if b then c₁ else c₀) w) s else pure (false, s)
  | .start n op x now, s => if op ≠ 0 then plain U k false (.start n op x.1 x.2 now) s else pure (none, s)
  | .step n ev f, s => plain U k false (.step n ev f) s

/-- What the oracles answered: leakage, two optional strings, and the optional outputs. -/
abbrev Res (Leak : Type) := List Leak × Option Bytes × Option Bytes × Option (List Bytes)

section generic
variable {Q' : Type} {R' : Q' → Type} {τ : Type}
  (be : ∀ q : Cli Sides, τ → Comp Q' R' (q.Ans Leak × τ))

def other (xs : List Bytes) : BAction → List Bytes
  | .blind xs' _ => xs'
  | _ => xs

noncomputable def ask (o : BObj pd) (a' : BAction) (t : τ) (f : Option Bool) : BAction → Comp Q' R' (Res Leak × τ)
  | .random n => if f.isSome then pure (([], none, none, none), t) else (fun x => (([], some (List.ofFn x), none, none), t)) <$>
      Comp.coin (PMF.uniformOfFintype (Fin n → Byte))
  | .validate ref pk => (fun r => ((r.1.1, r.1.2, none, none), r.2)) <$> be (.load (.full pk ref)) t
  | .load ref sh => (fun r => ((r.1.1, r.1.2, none, none), r.2)) <$> be (.load (.short sh ref)) t
  | .blind xs tag => if f.isSome then pure (([], none, none, none), t) else match o.key with
    | none => pure (([], none, none, none), t)
    | some k => (fun r => ((r.1.1, r.1.2, none, none), r.2)) <$>
        be (.start k tag (xs, k, other xs a')) t
  | .finalize resp => match o.opened with
    | [] => pure (([], none, none, none), t)
    | j :: _ => (fun r => ((r.1.1, none, none, r.1.2), r.2)) <$> be (.finish j resp) t
  | _ => pure (([], none, none, none), t)

def apply (w : BWorld pd) (o : BObj pd) (ev : BEvent) (fault : Option Bool) (r : Res Leak) :
    BAction → BEvent × BWorld pd × BObj pd
  | .read i => if i ≠ 2 then (ev, w, o) else
      (if fault.isSome then .failed .store else ofBytes U (w.wallets o.wallet), w, o)
  | .swap i old new => if i ≠ 2 then (ev, w, o) else
      (if fault.isSome then .failed .store else .flag (decide (w.wallets o.wallet = old)),
        if decide (w.wallets o.wallet = old) && fault != some false then
          { w with wallets := Function.update w.wallets o.wallet new } else w, o)
  | .random _ => (ofBytes U r.2.1, w, o)
  | .validate ref _ => if r.2.1.isNone then (failedB, { w with loads := w.loads + 1 }, o) else
      (ev, { w with loads := w.loads + 1, refs := ref :: w.refs }, { o with key := some w.loads })
  | .load ref _ => if r.2.1.isNone then (failedB, { w with loads := w.loads + 1 }, o) else
      (.flag true, { w with loads := w.loads + 1, refs := ref :: w.refs }, { o with key := some w.loads })
  | .blind .. => if fault.isSome then (failedB, w, o) else match o.key with
    | none => (failedB, w, o)
    | some _ => (ofBytes U r.2.1, { w with starts := w.starts + 1 }, { o with opened := o.opened ++ [w.starts] })
  | .finalize _ => match o.opened with
    | [] => (failedB, w, o)
    | _ :: rest => (((r.2.2.2.filter fun ys => (∀ y ∈ ys, y.length = num(digestBytes)) ∧ ys.length ≤ U).map .outputs).getD failedB,
        w, { o with opened := rest })
  | _ => (ev, w, o)

/-- The rest of a step, once the oracles have answered. -/
noncomputable def after (w : BWorld pd) (n : ℕ) (o : BObj pd) (ev : BEvent) (fault : Option Bool) (a : Act) (r : Res Leak) :
    Option BAction × BWorld pd :=
  let x := apply U w o ev fault r a.bytes
  enter seeB Cred.header x.2.1 n x.2.2 (step x.2.2.cfg x.2.2.mem x.2.2.pos (x.1.typed x.2.2.pos))

noncomputable def begin (w : BWorld pd) (n op : ℕ) (x : Bytes × Bytes) (now : ℕ) : Option BAction × BWorld pd :=
  match w.objs[n]? with
  | some o => enter seeB Cred.header w n { o with opened := [] } (start o.cfg o.mem op x.1 x.2 now)
  | none => (none, w)

open Classical in
noncomputable def create (k : Kind) (w : BWorld pd) (cfg : Cfg pd) (wallet : ℕ) : Bool × BWorld pd :=
  if ConfigOk cfg ∧ cfg.kind = k then
    (true, { w with objs := w.objs ++ [⟨cfg, {}, .idle, none, wallet, none, []⟩] }) else (false, w)

open Classical in
noncomputable def realG (k : Kind) (b : Bool) : ∀ q : MHQ pd, BWorld pd × τ → Comp Q' R' (q.Ans Leak × BWorld pd × τ)
  | .new c₀ c₁ i, (w, t) => pure <| if Adm c₀ c₁ then
      ((create k w (if b then c₁ else c₀) i).1, (create k w (if b then c₁ else c₀) i).2, t) else (false, w, t)
  | .start n op x now, (w, t) => pure <| if op ≠ 0 then ((begin w n op x now).1, (begin w n op x now).2, t) else (none, w, t)
  | .step n ev f, (w, t) =>
    match w.objs[n]? with
    | some o => match o.todo with
      | some a => (fun r => ((r.1.1, (after U w n o ev f a r.1).1), (after U w n o ev f a r.1).2, r.2)) <$>
          ask be o a.bytes t f a.bytes
      | none => pure (([], none), w, t)
    | none => pure (([], none), w, t)

/-- Zeros in place of the outputs. -/
def mask (k : Kind) (r : Res Leak) : Res Leak :=
  (r.1, r.2.1, r.2.2.1, r.2.2.2.map fun _ => List.replicate k.outputs (List.replicate num(digestBytes) 0))

open Classical in
/-- Both sides run in step, and each request is asked for with the inputs of both. -/
noncomputable def bothG (k : Kind) :
    ∀ q : MHQ pd, (BWorld pd × BWorld pd) × τ → Comp Q' R' (q.Ans Leak × (BWorld pd × BWorld pd) × τ)
  | .new c₀ c₁ i, (w, t) => pure <| if Adm c₀ c₁ then
      ((create k w.1 c₀ i).1, ((create k w.1 c₀ i).2, (create k w.2 c₁ i).2), t) else (false, w, t)
  | .start n op x now, (w, t) => pure <| if op ≠ 0 then
      ((begin w.1 n op x now).1, ((begin w.1 n op x now).2, (begin w.2 n op x now).2), t) else (none, w, t)
  | .step n ev f, (w, t) =>
    match w.1.objs[n]?, w.2.objs[n]? with
    | some o, some o' => match o.todo, o'.todo with
      | some a, some a' => (fun r => ((r.1.1, (after U w.1 n o ev f a (mask k r.1)).1),
          ((after U w.1 n o ev f a (mask k r.1)).2, (after U w.2 n o' ev f a' (mask k r.1)).2), r.2)) <$>
          ask be o a'.bytes t f a.bytes
      | _, _ => pure (([], none), w, t)
    | _, _ => pure (([], none), w, t)
end generic

abbrev MHAdv (M : Model Q R) (Leak : Type) (pd) := M.Adv (MHQ pd) (MHQ.Ans Leak)

def blank : BWorld pd := { wallets := fun _ => [] }

noncomputable def both (k : Kind) := bothG (pd := pd) (Leak := Leak) U (Q' := (M.E ⊕ Q) ⊕ Cli Sides)
  (R' := SumR (SumR M.RE R) (Cli.Ans Leak)) (fun q (u : Unit) => (·, u) <$> call q) k

/-- The adversary against request privacy. -/
noncomputable def toPriv (k : Kind) (A : MHAdv M Leak pd Bool) : M.Adv (Cli Sides) (Cli.Ans Leak) Bool :=
  Prod.fst <$> wrap (both U k) A ((blank, blank), ())

theorem serve_perform (w : BWorld pd) (o ev f a) (s : S.Clients) :
    serve (M := M) (S.clients ⊤) (performB U w o ev f a) s =
      hon ((fun r => ((r.1.1, apply U w o ev f r.1 a), r.2)) <$> ask (leftBe S ⊤) o a s f a) := by
  cases a
  case read r => simp only [performB, ask, apply]; by_cases h : r ≠ 2 <;> simp only [if_pos, if_neg, h, not_false_eq_true, ne_eq] <;> rfl
  case swap r o' n => simp only [performB, ask, apply]; by_cases h : r ≠ 2 <;> simp only [if_pos, if_neg, h, not_false_eq_true, ne_eq] <;> rfl
  case random n =>
    rw [performB, ask]; generalize PMF.uniformOfFintype (Fin n → Byte) = p
    split
    · rfl
    rw [serve_map, serve_coin, hon_map, hon_map, hon_coin, Functor.map_map, Functor.map_map]; rfl
  case validate | load =>
    simp only [performB, ask, apply, leftBe, serve_bind, serve_call, Comp.map_def, hon_bind,
      Comp.bind_assoc']
    congr 1; funext ⟨⟨l, r⟩, s'⟩
    cases r <;> rfl
  case blind =>
    simp only [performB, ask, apply]
    split
    · rfl
    cases o.key
    · rfl
    · simp [leftBe, Comp.map_def]
  case finalize =>
    simp only [performB, ask, apply]
    cases o.opened
    · rfl
    · simp [leftBe, Comp.map_def]
  all_goals rfl

theorem flat_real (k b) (A : MHAdv M Leak pd Bool) :
    S.withClients ⊤ (Prod.fst <$> wrap (hplain U k b) A blank) =
      M.run (Prod.fst <$> serve (realG U (leftBe S ⊤) k b) A (blank, {})) := by
  unfold withClients
  rw [serve_map, serve_wrap_of _ _ (realG U (leftBe S ⊤) k b)]
  · simp [Functor.map_map]
  · rintro (⟨c, c', i⟩ | ⟨n, op, x, now⟩ | ⟨n, ev, f⟩) ⟨w, s⟩
    · simp only [hplain, realG]; split <;> rfl
    · simp only [hplain, realG]; split <;> rfl
    · simp only [hplain, realG, plain]
      cases w.objs[n]? with
      | none => rfl
      | some o =>
        dsimp only
        cases o.todo with
        | none => rfl
        | some a => simp only [serve_map, serve_perform, hon_map, Functor.map_map]; rfl

theorem lr_call (c : Bool) (q : Cli Sides) (r : Refs) (s : S.Clients) :
    serve (M := M) (S.clients ⊤) (leftRight c q r) s = hon ((fun o => ((o.1, o.2.1), o.2.2)) <$> lrBe S c q (r, s)) := by
  rcases q with l | ⟨k, t, x₀, k₁, x₁⟩ | ⟨j, x⟩
  · simp [leftRight, lrBe, loadRef, Functor.map_map]
  · simp only [leftRight, lrBe]
    by_cases h : Fair r k k₁ x₀ x₁ <;> simp [h, Functor.map_map]
    rfl
  · simp [leftRight, lrBe, Functor.map_map]

theorem lr_ask (c : Bool) (o : BObj pd) (a a' f) (r : Refs) (s : S.Clients) :
    serve (M := M) (S.clients ⊤) (wrap (leftRight c) (ask (Q' := (M.E ⊕ Q) ⊕ Cli Sides)
      (R' := SumR (SumR M.RE R) (Cli.Ans Leak)) (fun q (u : Unit) => (·, u) <$> call q) o a' () f a) r) s =
      hon ((fun x => (((x.1, ()), x.2.1), x.2.2)) <$> ask (lrBe S c) o a' (r, s) f a) := by
  cases a
  case random n =>
    rw [ask, ask]; generalize PMF.uniformOfFintype (Fin n → Byte) = p; split <;> rfl
  case validate | load => simp only [ask, wrap_map, wrap_call, serve_map]; erw [lr_call]; simp [Functor.map_map]
  case blind =>
    simp only [ask]
    split
    · rfl
    cases o.key
    · rfl
    · simp only [wrap_map, wrap_call, serve_map]; erw [lr_call]; simp [Functor.map_map]
  case finalize =>
    simp only [ask]
    cases o.opened
    · rfl
    · simp only [wrap_map, wrap_call, serve_map]; erw [lr_call]; simp [Functor.map_map]
  all_goals rfl

/-- Both sides over the left-or-right oracles, with the state regrouped. -/
noncomputable def bothP (k : Kind) (c : Bool) (q : MHQ pd) (s : (((BWorld pd × BWorld pd) × Unit) × Refs) × S.Clients) :
    Comp Q R (q.Ans Leak × (((BWorld pd × BWorld pd) × Unit) × Refs) × S.Clients) :=
  (fun o => (o.1, ((o.2.1, ()), o.2.2.1), o.2.2.2)) <$> bothG U (lrBe S c) k q (s.1.1.1, s.1.2, s.2)

theorem flat_both (k c) (A : MHAdv M Leak pd Bool) :
    S.withClients ⊤ (Prod.fst <$> wrap (leftRight c) (toPriv U k A) []) =
      M.run (Prod.fst <$> serve (bothP S U k c) A ((((blank, blank), ()), []), {})) := by
  unfold withClients toPriv
  rw [wrap_map, wrap_wrap, serve_map, serve_map, serve_map, serve_wrap_of _ _ (bothP S U k c)]
  · simp [Functor.map_map]
  · rintro (⟨c, c', i⟩ | ⟨n, op, x, now⟩ | ⟨n, ev, f⟩) ⟨⟨⟨w, ⟨⟩⟩, r⟩, s⟩
    · simp only [both, bothP, bothG]; split_ifs <;> rfl
    · simp only [both, bothP, bothG]; split_ifs <;> rfl
    · simp only [both, bothP, bothG]
      split
      · split
        · simp [lr_ask, Functor.map_map]
        · rfl
      · rfl

end Sylvanite.Tok.Hide
