import Sylvanite.Spec.Final.RedAll
import Sylvanite.Proof.Math.Protocol.ConcreteSmall
import Sylvanite.Proof.Math.Final.ClientLeak
/-! The claims carry over to a function of the leakage. -/
open ENNReal
namespace Sylvanite.Final
open Model Scheme Bridge
variable {Z : Suite} [Nonempty (Fin Z.P.m)] {Leak Leak' : Type} (f : Leak → Leak')
  {S : Scheme Bytes (RB Bytes Block) Leak} {X : S.ClientSim} {L : S.Last} {Y C}
  {red : Reductions Z Leak} {k : Numbers} {good}

theorem Within.seeing {M : Model Bytes (RB Bytes Block)} {G α} {RG RG' : G → Type}
    (φ : ∀ q, RG q → RG' q) {A : M.Adv G RG' α} {s c n} (h : Within A s c n) :
    Within (seeing φ A) s c n :=
  ⟨h.hash.seeing φ, h.key.seeing φ, h.upkeep.seeing φ, h.eval.seeing φ, h.value.seeing φ,
    h.check.seeing φ, h.session.seeing φ, h.close.seeing φ, h.load.seeing φ, h.start.seeing φ,
    h.finish.seeing φ⟩

section laws
variable {Q : Type} {R : Q → Type} {S : Scheme Q R Leak} {X : S.ClientSim} {H : ∀ q, R q}

theorem mem_leak {α} {c : Comp Q R (Leak × α)} {l a}
    (h : (l, a) ∈ ((Prod.map f id <$> c).eval H).support) : ∃ l', (l', a) ∈ (c.eval H).support := by
  rw [Comp.eval_map] at h
  obtain ⟨⟨l', a'⟩, m, e⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  cases e; exact ⟨l', m⟩

theorem snd_leak {α} (c : Comp Q R (Leak × α)) :
    ((Prod.map f id <$> c).eval H).map Prod.snd = (c.eval H).map Prod.snd := by
  rw [Comp.eval_map, PMF.map_comp]; rfl

theorem Scheme.Consistent.mapLeak (h : S.Consistent H) : (S.mapLeak f).Consistent H :=
  fun s hs _ sk pk m t x => (mem_leak f m).elim fun l m =>
    (h s hs l sk pk m t x).trans (snd_leak f _).symm

theorem Scheme.Verifies.mapLeak (h : S.Verifies H) : (S.mapLeak f).Verifies H := fun sk t x y => by
  refine (snd_leak f _).trans ((h sk t x y).trans ?_)
  show _ = ((Prod.map f id <$> S.evaluate sk t x).eval H).map _
  rw [Comp.eval_map, PMF.map_comp]; rfl

theorem Scheme.ClientSim.Names.mapLeak (h : X.Names H) : (X.mapLeak f).Names H :=
  ⟨h.det, fun pk r _ ck m => (mem_leak f m).elim fun l m => h.full pk r l ck m⟩

theorem Scheme.ClientSim.NamesShort.mapLeak (h : X.NamesShort H) : (X.mapLeak f).NamesShort H :=
  fun pk r _ ck sh _ ck' a b c => (mem_leak f a).elim fun l a => (mem_leak f c).elim fun l' c =>
    h pk r l ck sh l' ck' a b c
end laws

theorem Secure.mapLeak (h : Secure (S.play good Rom) S X L Y C red k) :
    Secure ((S.mapLeak f).play good Rom) (S.mapLeak f) (X.mapLeak f) (L.mapLeak f) (Y.mapLeak f) C
      (red.seeing f) k where
  laws H := have ⟨a, b, c, d, e⟩ := h.laws H
    ⟨a.mapLeak f, b.mapLeak f, c.mapLeak f, d.mapLeak f, fun sk t x => (snd_leak f _).trans (e sk t x)⟩
  omu A n T a b c d e w := by
    have := h.omu _ n T (a.seeing (Srv.relabel f)) b c d e w
    exact ⟨(S.omuAdv_mapLeak f A).trans_le this.1, this.2⟩
  poprf A n T a b w := by
    have := h.poprf _ n T (a.seeing (Srv.relabel f)) b w
    exact ⟨(S.poprfAdv_mapLeak f Y A).trans_le this.1, this.2⟩
  omuAll A n T a b w := by
    have := h.omuAll _ n T (a.seeing (Srv.relabel f)) b w
    rw [← S.seeing_omu f A] at this
    exact ⟨(congrArg (· true) (S.real_mapLeak f _)).trans_le this.1, this.2⟩
  password g p A n T a b w := by
    have := h.password g p _ n T (a.seeing (Pw.relabel f)) b w
    exact ⟨(S.pwAdv_mapLeak f g p A).trans_le this.1, this.2⟩
  popriv1 A n T a w :=
    (S.popriv1Adv_mapLeak f A).trans_le (h.popriv1 _ n T (a.seeing (Pop1.relabel f)) w)
  priv A n T a w := (S.privAdv_mapLeak f A).trans_le (h.priv _ n T (a.seeing (Cli.relabel f)) w)
  sim lim A n T a w :=
    (S.simAdv_mapLeak f X false lim A).trans_le (h.sim lim _ n T (a.seeing (Cli.relabel f)) w)
  key A n T a w := (S.keyAdv_mapLeak f good A).trans_le (h.key _ n T (a.seeing (Cli.relabel f)) w)

def Batch.relabel : ∀ q : Batch, q.Ans Leak → q.Ans Leak'
  | .load _, r | .start .., r | .finish .., r => (r.1.map f, r.2)
  | .reveal _, r => r

theorem seeing_batch {Q R} {M : Model Q R} (m b q s) : seeing (M := M) (Cli.relabel f) (batch m b q s) =
    Prod.map (Batch.relabel f q) id <$> batch m b q s := by
  cases q
  · rfl
  · simp only [batch]; split_ifs <;> rfl
  · rfl
  · rfl

theorem Verifiable.mapLeak (h : Verifiable (S.play good Rom) S X k) :
    Verifiable ((S.mapLeak f).play good Rom) (S.mapLeak f) (X.mapLeak f) k where
  verif R A n T a w :=
    (S.verifAdv_mapLeak f R A).trans_le (h.verif R _ n T (a.seeing (Cli.relabel f)) w)
  uniq R A n T a w :=
    (S.uniqAdv_mapLeak f R A).trans_le (h.uniq R _ n T (a.seeing (Cli.relabel f)) w)
  exact R A n T a w :=
    (S.simAdv_mapLeak f X true R A).trans_le (h.exact R _ n T (a.seeing (Cli.relabel f)) w)
  popriv2 R A n T a w :=
    (S.popriv2Adv_mapLeak f R A).trans_le (h.popriv2 R _ n T (a.seeing (Pop2.relabel f)) w)
  batch R m b b' A n T x y a w := by
    have := h.batch R m b b' _ n T x y (a.seeing (Batch.relabel f)) w
    simpa only [play, withClients_mapLeak, seeing_map, seeing_wrap_of _ _ (seeing_batch f _ _)]
      using this
  unlink R m D len A n T x a w := by
    have := h.unlink R m D len _ n T x (a.seeing (Unlink.relabel f)) w
    simpa only [play, withClients_mapLeak, seeing_map, seeing_wrap_of _ _ (seeing_unlink f _ _ _)]
      using this

end Sylvanite.Final
