import Sylvanite.Spec.Suite
import Sylvanite.Proof.Impl.Tokens.DeskParts
import Sylvanite.Proof.Impl.Tokens.IndSuites
/-! Stored keys load again, under their own reference only: the suites and their hybrids. -/
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Scheme Final.Strings Final.Setting Sylvanite.Comp Tok.Ind
open Function (partialInv)
open Suite Seeding Bridge Consts Hash

/-- The part of `Keeps` on loading. -/
structure Reload {Q : Type} {R : Q → Type} {Leak} (S : Scheme Q R Leak) (short : Bytes → Comp Q R (Option Bytes))
    (H : ∀ q, R q) : Prop where
  validate : ∀ pk r, ∃ o, Gives H (S.validate pk (some r)) o
  stored : ∀ sh r, ∃ o, Gives H (S.stored sh r) o
  long : ∀ pk r l ck, May H (S.validate pk (some r)) (l, some ck) → num(digestBytes) ≤ pk.length
  again : ∀ pk r l ck sh, May H (S.validate pk (some r)) (l, some ck) → Gives H (short pk) (some sh) →
    ∃ l' ck', May H (S.stored sh r) (l', some ck') ∧ S.cref ck' = r
  binds : ∀ pk r r' l l' ck ck', May H (S.validate pk (some r)) (l, some ck) → May H (S.validate pk (some r')) (l', some ck') →
    r = r'
  bindsShort : ∀ sh r r' l l' ck ck', May H (S.stored sh r) (l, some ck) → May H (S.stored sh r') (l', some ck') →
    r = r'

section
variable {Q : Type} {R : Q → Type} {Leak Leak' : Type} {S : Scheme Q R Leak} {short : Bytes → Comp Q R (Option Bytes)} {H : ∀ q, R q}

theorem Reload.keeps {X : S.ClientSim} {mac} (h : Reload S short H) (f : Fine X mac short H)
    (t : ∀ k m y, Gives H (mac k m) y → y.length = num(digestBytes)) : Keeps X mac short H where
  fine := f
  validate := h.validate
  stored := h.stored
  long pk r l ck g := h.long pk r l ck (Final.may_of g)
  tag := t
  again pk r l ck sh g s := let ⟨l', ck', m, e⟩ := h.again pk r l ck sh (Final.may_of g) s; let ⟨_, y⟩ := h.stored sh r; ⟨l', ck', (Final.may_eq m y).symm ▸ y, e⟩
  binds pk r r' l l' ck ck' g g' := h.binds pk r r' l l' ck ck' (Final.may_of g) (Final.may_of g')
  bindsShort sh r r' l l' ck ck' g g' _ _ := h.bindsShort sh r r' l l' ck ck' (Final.may_of g) (Final.may_of g')

theorem Reload.mapLeak (h : Reload S short H) (f : Leak → Leak') : Reload (S.mapLeak f) short H := by
  have inv {β} {c : Comp Q R (Leak × β)} {l b} (m : May H (Prod.map f _root_.id <$> c) (l, b)) : ∃ l', May H c (l', b) := by
    obtain ⟨⟨l', _⟩, m', e⟩ := may_map m; cases e; exact ⟨l', m'⟩
  have det {β} {c : Comp Q R (Leak × β)} (g : ∃ o, Gives H c o) : ∃ o, Gives H (Prod.map f _root_.id <$> c) o :=
    let ⟨o, g⟩ := g; ⟨_, by rw [Gives, eval_map, g, PMF.pure_map]⟩
  refine ⟨fun _ _ => det (h.validate ..), fun _ _ => det (h.stored ..), fun _ _ _ _ m => let ⟨_, m⟩ := inv m; h.long _ _ _ _ m,
    fun _ _ _ _ _ m s => ?_, fun _ _ _ _ _ _ _ m m' => let ⟨_, m⟩ := inv m; let ⟨_, m'⟩ := inv m'; h.binds _ _ _ _ _ _ _ m m',
    fun _ _ _ _ _ _ _ m m' => let ⟨_, m⟩ := inv m; let ⟨_, m'⟩ := inv m'; h.bindsShort _ _ _ _ _ _ _ m m'⟩
  obtain ⟨_, m⟩ := inv m
  obtain ⟨l', ck', m, e⟩ := h.again _ _ _ _ _ m s
  exact ⟨f l', ck', by rw [May, eval_map]; exact (PMF.mem_support_map_iff ..).2 ⟨_, m, rfl⟩, e⟩

theorem Reload.reshort (h : Reload S short H) {short' : Bytes → Comp Q R (Option Bytes)} (e : ∀ pk, (short' pk).eval H = (short pk).eval H) : Reload S short' H :=
  { h with again := fun pk r l ck sh m s => h.again pk r l ck sh m ((e pk).symm.trans s) }
end

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N)

theorem typed_reload {H} (hH : T.Ok H) : Reload T.S₀ T.S₀.shorten H := by
  have hY := T.plain_attempts
  have pin {l₀ o r l ck} (e : (l, some ck) = expect (C := C) (N := N) (Leak := ℕ) (some r) (l₀, o)) : o = some ck ∧ r = kref C ck.kid := by
    have := Option.filter_eq_some_iff.1 (Prod.mk.inj e).2.symm
    exact ⟨this.1, of_decide_eq_true this.2⟩
  have ref {pk r l ck} (h : May H (T.S₀.validate pk (some r)) (l, some ck)) : r = kref C ck.kid :=
    let ⟨_, _, _, g⟩ := validate_eq hY (H := H) pk (some r); (pin (may_eq h g)).2
  have ld (sh) : ∃ l o, (loadShort C N sh).eval (zf H) = PMF.pure o ∧ ∀ r, Gives H (T.S₀.stored sh r) (expect (some r) (l, o)) := by
    obtain ⟨l, o, h, h'⟩ := hY.load (zf H) sh
    exact ⟨l, o, h', fun r => by simp only [Gives, S₀, Final.typed, eval_map, eval_zf, h, PMF.pure_map]⟩
  refine ⟨fun _ _ => (keyLaws hY hH).validate .., (keyLaws hY hH).stored, fun pk r l ck h => ?_, fun pk r l ck sh h hs => ?_,
    fun pk r r' l l' ck ck' h h' => ?_, fun sh r r' l l' ck ck' h h' => ?_⟩
  · obtain ⟨k, π, A, e, -, -⟩ := of_wValidate (of_validate hY h)
    have : num(digestBytes) ≤ (Final.cut pk).length := by
      rw [e]; change num(digestBytes) ≤ (C.encPk k _).length
      have : (List.ofFn (show Digest from k.seed)).length = num(digestWords) := List.length_ofFn
      simp only [encPk, bodyWords, List.length_append, Hash.length_bytes, this]; omega
    unfold Final.cut at this; split at this
    · exact this
    · simp at this
  · obtain rfl := ref h
    obtain ⟨k, π, A, e, hA, rfl⟩ := of_wValidate (of_validate hY h)
    have e1 : partialInv (fun k : PubKey C.hashes × List Word => C.encPk k.1 k.2) (Final.cut pk) =
        some (k, T.E.w π) := by
      rw [e]; exact Function.partialInv_left (encPk_inj T.fits.q) (k, T.E.w π)
    have hd : digest (H (.inl (hashIn (tg C.id 0 2) (T.E.w π)))) = zf H (.inr (.kid2 π)) :=
      ((hH _).trans ((hashEqs T.fits T.E _).kid2 π)).symm
    simp only [Gives, Final.typed, e1, eval_bind, eval_zf, eval_induced, eval_hash, PMF.pure_bind] at hs
    rw [show induced (zf H) (.inl (.expA k.seed)) = zf H (.inl (.inl (.expA k.seed))) from rfl,
      hA] at hs
    simp only [hashStr, eval_map, eval_ask, PMF.pure_map, hd] at hs
    obtain rfl := Option.some.inj (eq_of_pure ((PMF.pure_map (fun d : Digest => some (C.encPk k (List.ofFn d))) _).symm.trans hs))
    obtain ⟨l₁, o, g2, g1⟩ := ld (C.encPk k (List.ofFn (zf H (.inr (.kid2 π)))))
    have e2 : partialInv (fun k : PubKey C.hashes × Digest => C.encPk k.1 (List.ofFn k.2))
        (C.encPk k (List.ofFn (zf H (.inr (.kid2 π))))) = some (k, zf H (.inr (.kid2 π))) :=
      Function.partialInv_left (f := fun k : PubKey C.hashes × Digest => C.encPk k.1 (List.ofFn k.2))
        (fun a b e => by
          have := Prod.mk.inj (encPk_inj T.fits.q (a₁ := (a.1, _)) (a₂ := (b.1, _)) e)
          exact Prod.ext this.1 (List.ofFn_injective this.2)) (k, _)
    simp only [loadShort, e2, eval_bind, eval_induced, eval_hash, PMF.pure_bind] at g2
    rw [show induced (zf H) (.inl (.expA k.seed)) = zf H (.inl (.inl (.expA k.seed))) from rfl,
      hA] at g2
    obtain rfl := eq_of_pure g2
    refine ⟨l₁, ⟨_, k.mat, A⟩, Final.may_of ((g1 _).trans (congrArg _ (Prod.ext rfl ?_))), rfl⟩
    simp [expect, Option.filter]; rfl
  · obtain rfl : ck = ck' := Option.some.inj (eq_of_pure ((of_validate hY h).symm.trans (of_validate hY h')))
    rw [ref h, ref h']
  · obtain ⟨_, o, -, g⟩ := ld sh
    obtain ⟨a, rfl⟩ := pin (may_eq h (g r))
    obtain ⟨b, rfl⟩ := pin (may_eq h' (g r'))
    rw [Option.some.inj (a.symm.trans b)]

theorem plain_reload (O) : Reload T.S₁ T.S₁.shorten O := by
  have h := typed_reload T (T.ok_ext O)
  have e {α} (c : Comp (TQ C N) (TR C N) α) := T.eval_subst_lower O c
  exact ⟨fun pk r => (h.validate pk r).imp fun _ g => (e _).trans g, fun sh r => (h.stored sh r).imp fun _ g => (e _).trans g,
    fun pk r l ck m => h.long pk r l ck (T.may_lower O m),
    fun pk r l ck sh m s => let ⟨l', ck', m, x⟩ := h.again pk r l ck sh (T.may_lower O m) ((e _).symm.trans s)
      ⟨l', ck', (congrArg (_ ∈ ·.support) (e (T.S₀.stored sh r))).mpr m, x⟩,
    fun pk r r' l l' ck ck' m m' => h.binds pk r r' l l' ck ck' (T.may_lower O m) (T.may_lower O m'),
    fun pk r r' l l' ck ck' m m' => h.bindsShort pk r r' l l' ck ck' (T.may_lower O m) (T.may_lower O m')⟩

end Sylvanite.Tok.Desk

namespace Sylvanite.Impl.Tok
open Sylvanite.Tok Sylvanite.Tok.Desk Final Suites Headline
set_option maxRecDepth 8000

theorem roMac_tag (O k m y) (g : Final.Gives O (MacRom.roMac k m) y) : y.length = num(digestBytes) :=
  eq_of_pure ((Engine.roMac_eval O k m).symm.trans g) ▸ length_macWith ..

protected theorem _root_.Sylvanite.SuiteId.reload (s : SuiteId) (hv : s.verifiable) (O) : Reload s.D.spec s.D.lazySpec.shorten O :=
  (plain_reload s.setting O).reshort fun pk => ((s.clientLaws.reads' O).shorten pk).trans ((s.clientLaws.reads O).shorten pk).symm

protected theorem _root_.Sylvanite.SuiteId.keeps (s : SuiteId) (hv : s.verifiable) (O) : Desk.Keeps (s.D.sim.mapLeak Code.noAttempt) MacRom.roMac s.D.lazySpec.shorten O :=
  (((s.reload hv) O).mapLeak _).keeps ((s.fine hv) O) (roMac_tag O)

end Sylvanite.Impl.Tok
