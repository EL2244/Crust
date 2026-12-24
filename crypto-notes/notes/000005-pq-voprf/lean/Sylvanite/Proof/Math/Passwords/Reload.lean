import Sylvanite.Proof.Math.Final.LawsLast
import Sylvanite.Spec.Final.Refine
/-! A key loaded from the short form of a validated key is that key. -/
namespace Sylvanite.Final
open Function (partialInv)
open Suite Seeding Bridge Consts Hash Params _root_.Sylvanite.Comp

def Scheme.Reloads {Q R Leak} (S : Scheme Q R Leak) (H : ∀ q, R q) : Prop :=
  ∀ pk r l ck sh, (l, some ck) ∈ ((S.validate pk r).eval H).support → some sh ∈ ((S.shorten pk).eval H).support →
    ∃ l', (S.stored sh (S.cref ck)).eval H = PMF.pure (l', some ck)

/-- In the code, both keys stand for the same key of the specification. -/
theorem Scheme.Refines.reload {Q R Leak} {S S' : Scheme Q R Leak} {H} (ρ : S.Refines S' H) (h : S'.Reloads H)
    {pk r l a sh o} (hv : (l, some a) ∈ ((S.validate pk r).eval H).support)
    (hs : some sh ∈ ((S.shorten pk).eval H).support) (ho : o ∈ ((S.stored sh (S.cref a)).eval H).support) :
    ∃ a' b, o.2 = some a' ∧ ρ.ck a b ∧ ρ.ck a' b := by
  have side {α β : Type} {r : α → β → Prop} {p p'} (h : Coupled r p p') {a} (ha : a ∈ p.support) :
      ∃ b ∈ p'.support, r a b := by
    obtain ⟨c, rfl, rfl, hc⟩ := h
    obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
    exact ⟨_, (PMF.mem_support_map_iff _ _ _).2 ⟨x, hx, rfl⟩, hc x hx⟩
  obtain ⟨⟨l', _ | b⟩, m, -, c⟩ := side (ρ.validate pk r) hv <;> cases c
  rename_i c
  obtain ⟨l₂, e⟩ := h pk r l' b sh m (ρ.shorten pk r l a hv ▸ hs)
  obtain ⟨x, m', -, c'⟩ := side (ρ.stored sh (S.cref a)) ho
  rw [ρ.cref a b c, e, PMF.mem_support_pure_iff] at m'
  subst m'
  generalize o.2 = z at c'
  cases c' with | some c' => exact ⟨_, b, rfl, c, c'⟩

theorem Scheme.Reloads.mapLeak {Q R Leak Leak'} {S : Scheme Q R Leak} {H} (h : S.Reloads H) (f : Leak → Leak') :
    (S.mapLeak f).Reloads H := fun pk r l ck sh hv hs => by
  rw [eval_map] at hv
  obtain ⟨⟨l', o⟩, m, e⟩ := (PMF.mem_support_map_iff _ _ _).1 hv
  cases e
  obtain ⟨l₂, e⟩ := h pk r l' ck sh m hs
  exact ⟨f l₂, by rw [eval_map, e, PMF.pure_map]; rfl⟩

namespace Setting
variable {P : Params} {C : Consts P} {N} {T : Setting C N}

theorem reloads {H} {Leak} {Y : Parties C N Leak} (hY : T.Plain Y) (hH : T.Ok H) :
    (typed T.W Y T.Good).Reloads H := fun pk r l ck sh h hs => by
  have k := keyLaws hY hH
  obtain ⟨_, gs⟩ := k.shorten pk
  cases may_eq hs gs
  obtain ⟨k, π, A, e, hA, rfl⟩ := of_wValidate (of_validate hY h)
  have e1 : partialInv (fun k : PubKey C.hashes × List Word => C.encPk k.1 k.2) (cut pk) = some (k, T.E.w π) := by
    rw [e]; exact Function.partialInv_left (encPk_inj T.fits.q) (k, T.E.w π)
  have hd : digest (H (.inl (hashIn (tg C.id 0 2) (T.E.w π)))) = zf H (.inr (.kid2 π)) :=
    ((hH _).trans ((hashEqs T.fits T.E _).kid2 π)).symm
  simp only [Gives, typed, e1, eval_bind, eval_zf, eval_induced, eval_hash, PMF.pure_bind] at gs
  rw [show induced (zf H) (.inl (.expA k.seed)) = zf H (.inl (.inl (.expA k.seed))) from rfl, hA] at gs
  simp only [hashStr, eval_map, eval_ask, PMF.pure_map, hd] at gs
  obtain rfl := Option.some.inj (eq_of_pure
    ((PMF.pure_map (fun d : Digest => some (C.encPk k (List.ofFn d))) _).symm.trans gs))
  obtain ⟨l₁, o, g1, g2⟩ := hY.load (zf H) (C.encPk k (List.ofFn (zf H (.inr (.kid2 π)))))
  have e2 : partialInv (fun k : PubKey C.hashes × Digest => C.encPk k.1 (List.ofFn k.2))
      (C.encPk k (List.ofFn (zf H (.inr (.kid2 π))))) = some (k, zf H (.inr (.kid2 π))) :=
    Function.partialInv_left (f := fun k : PubKey C.hashes × Digest => C.encPk k.1 (List.ofFn k.2))
      (fun a b e => by
        have := Prod.mk.inj (encPk_inj T.fits.q (a₁ := (a.1, _)) (a₂ := (b.1, _)) e)
        exact Prod.ext this.1 (List.ofFn_injective this.2)) (k, _)
  simp only [loadShort, e2, eval_bind, eval_induced, eval_hash, PMF.pure_bind] at g2
  rw [show induced (zf H) (.inl (.expA k.seed)) = zf H (.inl (.inl (.expA k.seed))) from rfl, hA] at g2
  obtain rfl := eq_of_pure g2
  refine ⟨l₁, ?_⟩
  simp only [typed, eval_map, eval_zf, g1, PMF.pure_map]
  exact congrArg (fun o => PMF.pure (l₁, o)) (Option.filter_eq_some_iff.2 ⟨rfl, decide_eq_true rfl⟩)

theorem scheme_reloads (O : Bytes → Block) : (scheme T.W (attempts T.W) T.Good T.β).Reloads O := by
  intro pk r l ck sh a b
  have e {α} (c) := T.eval_subst_lower O (α := α) c
  exact (reloads T.plain_attempts (T.ok_ext O) pk r l ck sh (e _ ▸ a) (e _ ▸ b)).imp fun _ h => (e _).trans h

end Setting
end Sylvanite.Final
