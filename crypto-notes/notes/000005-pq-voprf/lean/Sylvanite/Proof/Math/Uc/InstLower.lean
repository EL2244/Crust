import Sylvanite.Proof.Math.Uc.Inst
import Sylvanite.Proof.Math.Final.LawsKey
import Sylvanite.Proof.Math.Final.World
/-! The laws over strings follow from laws of the typed programs. -/
namespace Sylvanite.Final.Uc
open Function (partialInv)
open Bridge Hash
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {W : (C.suite N).Codec}
  {Leak : Type} {Y : Parties C N Leak} {Good : P.PkWit → Prop}
  {X : (typed W Y Good).ClientSim} (dev : X.Dev → P.F) (L : (typed W Y Good).Last)
  (Ec : (typed W Y Good).Echo X)

/-- The string of a last query. -/
noncomputable abbrev lastIn (C : Consts P) (r t x : Bytes) (v : P.F) : Bytes :=
  h2In C ((partialInv (kref C) r).getD 0, t, x, Params.encF v)

abbrev OkLens (P : Params) (lens : List ℕ) : Prop := lens.length = P.nMain ∧ ∀ n ∈ lens, n < 65535

/-- The laws of the simulated client and of the last query. -/
structure SimLaws (H : ∀ q, TR C N q) : Prop where
  honest : (typed W Y Good).HonestLaws X Ec.reply Ec.again H
  last : (typed W Y Good).LastLaws L H
  point : ∀ sk t x o, Gives (zf H) (symbol W sk.1.coins.k (kref C sk.1.kid) t x) o →
    Gives H (L.point sk t x) (o.map fun c => .inl (lastIn C (kref C sk.1.kid) t x c))
  fn : ∀ ck d t x, (X.fn ck d t x).eval H = (keyFn W Good ck (dev d) t x).eval (zf H)
  start : ∀ ck t lens l o, May H (X.start ck t lens) (l, some o) →
    OkLens P lens ∧ ∀ n ∈ lens, ∃ l', Gives H (L.permit (kref C ck.kid) t n) (l', true)
  relen : ∀ ck t lens lens', OkLens P lens → OkLens P lens' →
    (X.start ck t lens).eval H = (X.start ck t lens').eval H
  ratio : ∀ ck t lens l req st, May H (X.start ck t lens) (l, some (req, st)) → ∀ a,
    Gives H (Ec.reply st) a → ∀ r l' d st', May H (X.finish st r) ((l', some d), st') →
      d.map dev = ratio W r a ∧ ((∀ e ∈ d, e = X.one) → r = a)
  dev_ne : ∀ ck t lens l req st, May H (X.start ck t lens) (l, some (req, st)) →
    ∀ r l' d st', May H (X.finish st r) ((l', some d), st') → ∀ e ∈ d, dev e ≠ 0
  again : ∀ pk t r a l b, May H (Ec.again pk t r a) (l, some b) → b = a

variable (W Y Good) in
/-- The laws of the real parties. -/
structure PartyLaws (H : ∀ q, TR C N q) : Prop where
  key : (typed W Y Good).KeyLaws H
  symbol : ∀ k r t x, ∃ o, Gives (zf H) (symbol W k r t x) o ∧ ∀ c, o = some c → c ≠ 0 ∧ ∀ v,
    (partialInv (h2Of W) (lastIn C r t x v)).map
      (fun a => (kref C a.1, W.tag a.2.1, W.input a.2.2.1, a.2.2.2)) = some (r, t, x, v)
  fn : ∀ ck δ t x o, Gives (zf H) (Uc.symbol W ((C.suite N).keyOf Good ck.K) (kref C ck.kid) t x) o →
    Gives (zf H) (keyFn W Good ck δ t x)
      (o.map fun c => encD (digest (H (.inl (lastIn C (kref C ck.kid) t x (δ * c))))))
  keyOf : ∀ sk pk l ck, (typed W Y Good).Honest H sk pk →
    Gives H ((typed W Y Good).validate pk (some (kref C sk.1.kid))) (l, some ck) →
    (C.suite N).keyOf Good ck.K = sk.1.coins.k
  unpinned : ∀ pk r l ck, Gives H ((typed W Y Good).validate pk r) (l, some ck) →
    ∃ l', Gives H ((typed W Y Good).validate pk none) (l', some ck)
  repinned : ∀ pk r l ck, Gives H ((typed W Y Good).validate pk r) (l, some ck) →
    ∃ l', Gives H ((typed W Y Good).validate pk (some (kref C ck.kid))) (l', some ck)
  correct : ∀ sk pk l ck, (typed W Y Good).Honest H sk pk →
    Gives H ((typed W Y Good).validate pk (some (kref C sk.1.kid))) (l, some ck) →
    ∀ t xs l₁ req st, May H ((typed W Y Good).blind ck t xs) (l₁, some (req, st)) →
    (∀ o, May H ((typed W Y Good).blindEval sk t req) o → o.2.isSome) ∧
    ∀ req' l₂ a, (typed W Y Good).reqId req' = (typed W Y Good).reqId req →
    May H ((typed W Y Good).blindEval sk t req') (l₂, some a) →
    ∀ ys, List.Forall₂ (fun x y => ∃ l₃, Gives H ((typed W Y Good).evaluate sk t x) (l₃, some y)) xs ys →
    ∀ o, May H ((typed W Y Good).finalize st a) o → o.1.2 = some ys

theorem expect_ref {H : ∀ q, TR C N q} {c : Comp (TQ C N) (TR C N) (Leak × Option (C.suite N).ClientKey)}
    {r l ck} (h : Gives H (expect (some r) <$> c) (l, some ck)) : kref C ck.kid = r := by
  obtain ⟨o, -, e⟩ := may_map (may_of h)
  have := (Option.filter_eq_some_iff.1 (Prod.mk.inj e).2).2
  exact (by simpa using this : r = _).symm

variable {dev L Ec} {ι : ∀ q, Comp Bytes (RB Bytes Block) (TR C N q)} {O : Bytes → Block}
  {H : ∀ q, TR C N q}

section
variable {α : Type} {c : Comp (TQ C N) (TR C N) α} (h : Lowers ι O H c) {x : α}
include h
theorem Lowers.up (g : Gives H c x) : Gives O (c.subst ι) x := h.trans g
theorem Lowers.down (g : Gives O (c.subst ι) x) : Gives H c x := h.symm.trans g
theorem Lowers.may (g : May O (c.subst ι) x) : May H c x := by
  rwa [May, h] at g
end

variable (a : Agrees L Ec ι O H)
include a

theorem Agrees.keyLaws (h : (typed W Y Good).KeyLaws H) : ((typed W Y Good).lower ι).KeyLaws O where
  validate pk r := (h.validate pk r).imp fun _ => (a.validate ..).up
  shorten pk := (h.shorten pk).imp fun _ => (a.shorten ..).up
  stored sh r := (h.stored sh r).imp fun _ => (a.stored ..).up
  fn pk r t x := (h.fn pk r t x).imp fun _ => (a.fn ..).up
  same _ _ _ _ _ _ _ g g' := h.same _ _ _ _ _ _ _ ((a.validate ..).down g) ((a.validate ..).down g')
  short _ _ _ _ _ _ _ g g' g'' := h.short _ _ _ _ _ _ _ ((a.validate ..).down g)
    ((a.shorten ..).down g') ((a.stored ..).down g'')
  outs _ _ _ _ _ _ g _ _ _ _ g' := h.outs _ _ _ _ _ _ ((a.blind ..).may g) _ _ _ _ ((a.finalize ..).may g')
  once _ _ _ _ g _ _ _ g' := h.once _ _ _ _ ((a.finalize ..).may g) _ _ _ ((a.finalize ..).may g')

theorem Agrees.honestLaws (h : (typed W Y Good).HonestLaws X Ec.reply Ec.again H) :
    ((typed W Y Good).lower ι).HonestLaws (X.lower ι) (fun st => (Ec.reply st).subst ι)
      (fun pk t r b => (Ec.again pk t r b).subst ι) O where
  names := ⟨fun ck d t x => (h.names.det ck d t x).imp fun _ => (a.xfn ..).up,
    fun _ _ _ _ g t x => (a.xfn ..).trans
      ((h.names.full _ _ _ _ ((a.validate ..).may g) t x).trans (a.fn ..).symm)⟩
  consistent s hs _ _ _ g t x := (a.fn ..).trans ((h.consistent s hs _ _ _ ((a.keyGen _).may g) t x).trans
    (congrArg (PMF.map Prod.snd) (a.evaluate ..).symm))
  loads s hs _ _ _ g :=
    let ⟨l, ck, e, e'⟩ := h.loads s hs _ _ _ ((a.keyGen _).may g); ⟨l, ck, (a.validate ..).up e, e'⟩
  answer s hs _ _ _ g _ _ g₁ _ _ _ _ _ g₂ :=
    let ⟨r, e₁, e₂, e₃, e₄⟩ := h.answer s hs _ _ _ ((a.keyGen _).may g) _ _ ((a.validate ..).down g₁)
      _ _ _ _ _ ((a.start ..).may g₂)
    ⟨r, (a.reply _).up e₁, fun q e => (a.blindEval ..).trans ((e₂ q e).trans (a.again ..).symm),
      fun o m => e₃ o ((a.blindEval ..).may m), fun o m => e₄ o ((a.finish ..).may m)⟩
  devs _ _ _ _ _ _ g _ _ _ _ g' := h.devs _ _ _ _ _ _ ((a.start ..).may g) _ _ _ _ ((a.finish ..).may g')
  once _ _ _ _ g _ _ _ g' := h.once _ _ _ _ ((a.finish ..).may g) _ _ _ ((a.finish ..).may g')

theorem Agrees.lastLaws (h : (typed W Y Good).LastLaws L H)
    (hp : ∀ sk t x q, Gives H (L.point sk t x) (some q) → ∃ b, q = .inl b) :
    ((typed W Y Good).lower ι).LastLaws (L.left ι) O where
  name r := (h.name r).imp fun _ => (a.name _).up
  point sk t x := by
    obtain ⟨o, g, h1, l, l', ok, h2, h3, h4, h5, h6⟩ := h.point sk t x
    obtain ⟨o, rfl⟩ : ∃ o' : Option Bytes, o = o'.map .inl := by
      cases o with
      | none => exact ⟨none, rfl⟩
      | some q => obtain ⟨b, rfl⟩ := hp _ _ _ _ g; exact ⟨some b, rfl⟩
    have e : (o.map Sum.inl).map (fun q => L.out q (H q)) = o.map fun q => (L.left ι).out q (O q) := by
      cases o with
      | none => rfl
      | some b => exact congrArg (fun r => some (L.out (.inl b) r)) (a.str b)
    rw [e] at h2 h6; rw [Option.isSome_map] at h4 h5 h6
    refine ⟨o, ?_, fun q nm hq hn => h1 _ nm (by rw [hq]; rfl) ((a.name _).down hn), l, l', ok,
      (a.evaluate ..).up h2, (a.permit ..).up h3, h4, h5, fun y => ?_⟩
    · refine (Comp.eval_map ..).trans ((congrArg _ ((a.point ..).up g)).trans ((PMF.pure_map ..).trans ?_))
      cases o <;> rfl
    · obtain ⟨l'', v1, v2⟩ := h6 y
      exact ⟨l'', (a.verify ..).up v1, fun e => (a.verdict ..).up (v2 e)⟩

theorem Agrees.sym {k r t x o} : Gives O ((liftR (Uc.symbol W k r t x) : Comp (TQ C N) (TR C N) _).subst ι) o ↔
    Gives (zf H) (Uc.symbol W k r t x) o := by
  simp only [Gives]; rw [a.symbol, eval_zf]

theorem Agrees.laws (E : Finder C N) (p : PartyLaws W Y Good H) (s : SimLaws dev L Ec H) :
    Laws (aux W dev L E Ec ι) encD O where
  key := a.keyLaws p.key
  honest := a.honestLaws s.honest
  last := a.lastLaws s.last fun sk t x q g => by
    obtain ⟨o, e, -⟩ := p.symbol sk.1.coins.k (kref C sk.1.kid) t x
    have := eq_of_pure (g.symm.trans (s.point sk t x o e))
    cases o <;> cases this
    exact ⟨_, rfl⟩
  derive m _ l := ⟨_, (PMF.mem_support_map_iff ..).2 ⟨digest (H (.inl (deriveIn C m l))), by simp, rfl⟩,
    (a.derive ..).up ((Comp.eval_map ..).trans ((congrArg _ ((Comp.eval_map ..).trans
      (PMF.pure_map ..))).trans (PMF.pure_map ..)))⟩
  symbol k r t x := (p.symbol k r t x).imp fun _ e => ⟨a.sym.2 e.1, e.2⟩
  point sk t x o g := by
    refine (Comp.eval_map ..).trans ((congrArg _ ((a.point ..).up (s.point sk t x o (a.sym.1 g)))).trans
      ((PMF.pure_map ..).trans ?_))
    cases o <;> rfl
  fn ck d t x o g := by
    refine (a.xfn ..).trans ((s.fn ..).trans ((p.fn ck _ t x o (a.sym.1 g)).trans ?_))
    simp only [a.str]; rfl
  keyOf sk pk l ck m g := p.keyOf sk pk l ck
    (let ⟨s, hs, l, e⟩ := m; ⟨s, hs, l, (a.keyGen _).may e⟩) ((a.validate ..).down g)
  pinned _ _ _ _ g := expect_ref ((a.validate ..).down g)
  pinnedShort _ _ _ _ g := expect_ref ((a.stored ..).down g)
  unpinned _ _ _ _ g := (p.unpinned _ _ _ _ ((a.validate ..).down g)).imp fun _ => (a.validate ..).up
  repinned _ _ _ _ g := (p.repinned _ _ _ _ ((a.validate ..).down g)).imp fun _ => (a.validate ..).up
  start _ _ _ _ _ g :=
    let ⟨e, e'⟩ := s.start _ _ _ _ _ ((a.start ..).may g)
    ⟨e.1, decide_eq_true e, fun n hn => (e' n hn).imp fun _ => (a.permit ..).up⟩
  relen ck t _ _ g g' := by
    refine (a.start ..).trans ((s.relen ck t _ _ (of_decide_eq_true g) (of_decide_eq_true g')).trans
      ((a.start ..).symm.trans ((PMF.map_id _).symm.trans (congrArg (PMF.map · _) ?_))))
    funext ⟨_, o⟩
    cases o <;> rfl
  relenFin _ _ _ := (PMF.map_id _).symm
  ratio _ _ _ _ _ _ g _ g₁ _ _ _ _ g₂ :=
    s.ratio _ _ _ _ _ _ ((a.start ..).may g) _ ((a.reply _).down g₁) _ _ _ _ ((a.finish ..).may g₂)
  dev_ne _ _ _ _ _ _ g _ _ _ _ g₂ := s.dev_ne _ _ _ _ _ _ ((a.start ..).may g) _ _ _ _ ((a.finish ..).may g₂)
  again _ _ _ _ _ _ g := s.again _ _ _ _ _ _ ((a.again ..).may g)
  correct sk pk l ck m g t xs l₁ req st b :=
    let ⟨e, e'⟩ := p.correct sk pk l ck (let ⟨s, hs, l, e⟩ := m; ⟨s, hs, l, (a.keyGen _).may e⟩)
      ((a.validate ..).down g) t xs l₁ req st ((a.blind ..).may b)
    ⟨fun o m => e o ((a.blindEval ..).may m), fun q l₂ r i m ys f o m' =>
      e' q l₂ r i ((a.blindEval ..).may m) ys (f.imp fun _ _ => Exists.imp fun _ => (a.evaluate ..).down) o
        ((a.finalize ..).may m')⟩

end Sylvanite.Final.Uc
