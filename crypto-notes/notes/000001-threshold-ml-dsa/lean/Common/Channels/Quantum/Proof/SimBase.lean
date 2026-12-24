import Common.Channels.Quantum.Proof.Joins
import Common.Channels.Quantum.Proof.CoreTools
/-! # The parties' code over a world that draws

`coreD` is `coreW` for a world whose answers are draws on a state of its own, so that a table drawn as it is read is part
of that state. Each host of the joins is of this form. -/
noncomputable section
namespace Common.Channels.Quantum
open Classical Finset Function Common.Threshold Suite Prog Fixed
variable {τ : Types} [LinearOrder τ.Id] {ρ : Rounds τ.Id} {Γ : Suite ρ} {β κ : Type}

/-- A world's answers, as draws. -/
structure DM (Γ : Suite ρ) (κ : Type) where
  get : κ → Pt Γ → Draws (Γ.Com × κ)
  commit : ρ.At → τ.Id → κ → Draws ((Γ.Rnd × Γ.Com) × κ)
  release : ρ.At → τ.Id → Γ.Rnd → κ → Draws (Γ.Rnd × κ)
variable (m : DM Γ κ) (bad : τ.Id → Prop)
def primD (c : Option τ.Id) : (x : Γ.Prim) → WSt Γ κ → Draws (x.Ans × WSt Γ κ)
  | .stream j x, s => match c with
    | some i => if bad i then pure ((0, 0, default), s) else
      if bad j then pure (Γ.F (s.named (Γ.keyOf x.2.2.2.1.1) i j) (Γ.hashed x), s)
      else (fun r => (r.1, { s with tab := r.2 })) <$> lookup s.tab (Γ.handle i j x, x)
    | none => pure ((0, 0, default), s)
  | .G a j r, s => (fun y => (y.1, { s with k := y.2 })) <$> m.get s.k (a, j, r)
  | .key n i j k, s => pure ((), { s with named := update s.named n (update (s.named n) i (update (s.named n i) j k)) })
def runD (s : WSt Γ κ) (c : Option τ.Id) (p : Γ.Code β) : Draws (β × WSt Γ κ) := p.serve (primD m bad c) s
def emitD (i : τ.Id) (n : ℕ) (e : Γ.Proof) (s : WSt Γ κ) : Act ρ ρ.V ρ.D → Draws (Γ.Msg × WSt Γ κ)
  | .commit a δ => if ρ.Member i a ∧ ¬ (s.loc i).used (ρ.ctx a.1) then
      runD m bad s i (zeroShare i (·.2.1) .check (a, (s.loc i).hist n) a.2) >>= fun z => m.commit a i z.2.k >>= fun y =>
      (fun t => (.commitment (y.1.2.1, y.1.2.2 + Γ.enc (δ + z.1)) t.1,
        { t.2 with loc := update t.2.loc i ((s.loc i).vow n a (y.1.2.1, y.1.2.2 + Γ.enc (δ + z.1)) y.1.1) })) <$>
      runD m bad { z.2 with k := y.2 } i (tagsTo i (.commitment (y.1.2.1, y.1.2.2 + Γ.enc (δ + z.1))) (a, (s.loc i).hist n) a.2)
    else pure (.none, s)
  | .release a => match (s.loc i).own a with
    | some o => m.release a i o.2.2 s.k >>= fun y => (fun t => (t.1.1, { t.2 with loc := update s.loc i t.1.2 })) <$>
      runD m bad { s with k := y.2 } i
        (Suite.emit i n e { s.loc i with own := update (s.loc i).own a (some (o.1, o.2.1, y.1)) } (.release a))
    | none => pure (.none, s)
  | x => (fun r => (r.1.1, { r.2 with loc := update s.loc i r.1.2 })) <$> runD m bad s i (Suite.emit i n e (s.loc i) x)
def coreD : (x : Core Γ) → WSt Γ κ → Draws (x.Ans × WSt Γ κ)
  | .hear i e, s => if bad i then pure (False, s) else (fun r => (r.1.1, { r.2 with
      loc := update s.loc i r.1.2, cur := update s.cur i (if r.1.1 then some e else none) })) <$>
      runD m bad s i (Suite.hear i (s.loc i) e)
  | .emit i n x, s => if bad i ∨ ¬ Allowed (s.cur i) (s.loc i) x then pure (.none, s) else
      emitD m bad i n ((s.cur i).getD .none) s x
  | .prim c y, s => if ∀ i ∈ c, bad i then runD m bad s c (.ask y .ret) else pure (y.idle, s)

/-! ## Code that does not call `G` -/
def NoG : Γ.Prim → Prop | .G .. => False | _ => True
/-- The primitives on the named keys and the tags alone. -/
def prim0 (c : Option τ.Id) : (x : Γ.Prim) → Channels.Named Γ × Table Γ → Draws (x.Ans × Channels.Named Γ × Table Γ)
  | .stream j x, z => match c with
    | some i => if bad i then pure ((0, 0, default), z) else
      if bad j then pure (Γ.F (z.1 (Γ.keyOf x.2.2.2.1.1) i j) (Γ.hashed x), z)
      else (fun r => (r.1, z.1, r.2)) <$> lookup z.2 (Γ.handle i j x, x)
    | none => pure ((0, 0, default), z)
  | .G .., z => pure ((default, 0), z)
  | .key n i j k, z => pure ((), update z.1 n (update (z.1 n) i (update (z.1 n i) j k)), z.2)
theorem serve_only {Q Q' σ σ' : Type} {R : Q → Type} {R' : Q' → Type} {G : Q → Prop} (abs : σ → σ')
    {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → σ' → Prog Q' R' (R x × σ')}
    (e : ∀ x s, G x → h' x (abs s) = (fun r => (r.1, abs r.2)) <$> h x s) {p : Prog Q R β} (hp : Only G p) (s : σ) :
    p.serve h' (abs s) = (fun r => (r.1, abs r.2)) <$> p.serve h s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b (hp b) s)
  | ask x k ih =>
    show h' x (abs s) >>= _ = _ <$> (h x s >>= _)
    rw [e x s hp.1]
    simp only [_root_.map_bind, bind_map_left]
    exact congrArg _ (funext fun r => ih r.1 (hp.2 r.1) r.2)
theorem runD_noG (s : WSt Γ κ) (c : Option τ.Id) {p : Γ.Code β} (hp : Only NoG p) : runD m bad s c p =
    (fun r => (r.1, { s with named := r.2.1, tab := r.2.2 })) <$> p.serve (prim0 bad c) (s.named, s.tab) := by
  refine serve_only (fun z : Channels.Named Γ × Table Γ => ({ s with named := z.1, tab := z.2 } : WSt Γ κ)) (fun x z g => ?_) hp
    (s.named, s.tab)
  cases x with
  | G => exact g.elim
  | key => rfl
  | stream j x =>
    cases c with
    | none => rfl
    | some i =>
      simp only [primD, prim0]
      split_ifs
      · rfl
      · rfl
      · rw [Functor.map_map]
theorem noG_tags (i : τ.Id) (l : Label Γ.Fp Γ.W Γ.Rnd) (v : Γ.View) (T : Finset τ.Id) : Only NoG (tagsTo i l v T) :=
  Only.mapM fun _ _ => ⟨trivial, fun _ => trivial⟩
theorem noG_share {M : Type} [AddCommGroup M] (i : τ.Id) (read : Γ.Stream → M) (l : Label Γ.Fp Γ.W Γ.Rnd) (v : Γ.View)
    (T : Finset τ.Id) : Only NoG (zeroShare i read l v T) :=
  Only.map _ (Only.mapM fun _ _ => ⟨trivial, fun _ => trivial⟩)
/-- The message and the state at a release. -/
theorem emit_release (i : τ.Id) (n : ℕ) (a : ρ.At) (L tags) (l : Γ.Local) (h c r) :
    Suite.emit i n (.commitments a L tags) { l with own := update l.own a (some (h, c, r)) } (.release a) =
      (fun ts => (.opening r ts, ⟨update l.hist n (h ++ [.inl (listOf a.2 L)]), l.sent, l.used,
        update l.own a (some (h, c, r)), update l.got a (some L), l.dead⟩)) <$> tagsTo i (.opening r) (a, h ++ [.inl (listOf a.2 L)]) a.2 := by
  simp only [Suite.emit, Local.after, update_self]
theorem allowed_release {cur : Option Γ.Proof} {l : Γ.Local} {a : ρ.At} (h : Allowed cur l (.release a)) :
    (∃ L tags, cur.getD .none = .commitments a L tags) ∧ l.got a = none := by
  obtain ⟨⟨e, he, ha⟩, g⟩ := h
  refine ⟨?_, g⟩
  cases e <;> simp only [Proof.releases, reduceCtorEq, Option.some.injEq] at ha
  subst ha
  exact ⟨_, _, by rw [Option.mem_def.1 he]; rfl⟩
end Common.Channels.Quantum
