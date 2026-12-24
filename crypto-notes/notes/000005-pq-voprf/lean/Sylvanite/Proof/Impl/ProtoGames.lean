import Sylvanite.Spec.Code.ProtoGames
import Sylvanite.Proof.Impl.ProtoMain
import Sylvanite.Proof.Math.Protocol.Bytes.WireOmu
/-! The code computes the honest parties of Spec/WireGames.lean. -/
open Aeneas Aeneas.Std sylvanite_core Function
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Params Hash

theorem Computes.refuse {Q : Type} {R : Q → Type} {α β : Type} {H : ∀ q, R q} {rel : α → β → Prop}
    {r : core.result.Result α params_ctx.Error} (h : ¬ IsOk r) :
    Computes H (pure none : Comp Q R (Option β)) rel r := by
  cases r with
  | Ok a => exact (h ⟨a, rfl⟩).elim
  | Err _ => exact ⟨none, rfl, trivial⟩

theorem Computes.map {Q : Type} {R : Q → Type} {α β γ δ : Type} {H : ∀ q, R q}
    {c : Comp Q R δ} {g : δ → Option β} {g' : δ → Option γ} {f : β → γ} {rel : α → β → Prop}
    {rel' : α → γ → Prop} {r} (h : Computes H (g <$> c) rel r) (hg : ∀ d, g' d = (g d).map f)
    (hr : ∀ a b, rel a b → rel' a (f b)) : Computes H (g' <$> c) rel' r := by
  obtain ⟨o, h1, h2⟩ := h
  rw [Comp.val_map] at h1
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 h1
  refine ⟨g' d, by rw [Comp.val_map, hd]; rfl, ?_⟩
  rw [hg]
  cases r <;> cases hd : g d <;> rw [hd] at h2
  exacts [h2.elim, hr _ _ h2, trivial, h2.elim]

theorem computes_wBlind {S : Suite} {Z : Seeding S} {W : S.Codec} {H : ∀ q, Z.R q} {α : Type}
    {ck info inputs rnd} {rel : α → _ → Prop} {rel' : α → _ → Prop} {r}
    (h1 : IsOk r → ∃ t xs, info = W.tag t ∧ inputs = W.inputs xs)
    (h2 : ∀ t xs, info = W.tag t → inputs = W.inputs xs → Computes H (Z.blind ck t xs rnd) rel r)
    (hr : ∀ a b, rel a b → rel' a (W.req b.1, b.2)) :
    Computes H (Prod.snd <$> Z.wBlind W ck info inputs rnd) rel' r := by
  unfold Seeding.wBlind
  rcases e : partialInv W.tag info with _ | t
  · refine .refuse fun ok => ?_
    obtain ⟨t, -, ht, -⟩ := h1 ok
    exact partialInv_none.1 e ⟨t, ht.symm⟩
  rcases e' : partialInv W.inputs inputs with _ | xs
  · refine .refuse fun ok => ?_
    obtain ⟨-, xs, -, hx⟩ := h1 ok
    exact partialInv_none.1 e' ⟨xs, hx.symm⟩
  · simp only [Functor.map_map]
    exact (h2 t xs (partialInv_some e).symm (partialInv_some e').symm).map
      (f := fun o => (W.req o.1, o.2)) (fun _ => rfl) hr

namespace Env
variable (E : Env)

variable {E}

theorem Plays.congr {Q : Type} {R : Q → Type} {H : ∀ q, R q} {run : ∀ {α}, E.Z.M α → Comp Q R α}
    (h : E.Plays E.H fun c => c) (e : ∀ {α} (c : E.Z.M α), c.val E.H = (run c).val H) :
    E.Plays H @run := by
  have k : ∀ {α β} {c : E.Z.M (Option β)} {rel : α → β → Prop} {r},
      Computes E.H c rel r → Computes H (run c) rel r := fun ⟨o, h1, h2⟩ => ⟨o, e _ ▸ h1, h2⟩
  exact ⟨fun s => WP.spec_mono (h.generate s) fun _ => k,
    fun b => WP.spec_mono (h.validate b) fun _ => k,
    fun a b c d f g => WP.spec_mono (h.blind a b c d f g) fun _ => k,
    fun a b c d g => WP.spec_mono (h.blindEvaluate a b c d g) fun _ => k,
    fun a b c g => WP.spec_mono (h.finalize a b c g) fun _ => k,
    fun a b c d f g => WP.spec_mono (h.evaluate a b c d f g) fun _ => k⟩

theorem Refines.plays (R : E.Refines) (wc : ∀ π, E.nz.wfCl π) (wk : ∀ π, E.nz.wfPk π) :
    E.Plays E.H fun c => c where
  generate seed := WP.spec_mono (R.generate seed) fun r ⟨o, h1, h2⟩ => ⟨o, h1, by
    rcases r with b | _ <;> rcases o with _ | ⟨a, k⟩
    · exact h2
    · obtain ⟨rs, es, -, hs, -⟩ := WP.spec_imp_exists (R.loadSk b.2.deref)
      obtain ⟨srv, rfl, hsrv⟩ := hs _ a k h1 (by rw [deref_val]; exact h2.2.2)
      exact ⟨h2.2.1, srv, es, hsrv⟩
    · exact h2
    · exact h2⟩
  validate b := WP.spec_mono (R.validate b) fun r ⟨h1, h2⟩ => by
    unfold Seeding.wValidate
    rcases e : partialInv E.codec.pk (bytesV b.val) with _ | k
    · refine .refuse fun ok => ?_
      obtain ⟨pk, π, -, hb⟩ := h1 ok
      exact partialInv_none.1 e ⟨(pk, π), hb.symm⟩
    · exact h2 _ _ (wk _) (partialInv_some e).symm
  blind key ck info inputs rnd hk := WP.spec_mono (R.blind key ck info inputs rnd hk)
    fun _ ⟨h1, h2⟩ => computes_wBlind h1 h2 fun _ _ h => h.2
  blindEvaluate srv k info req hk := WP.spec_mono (R.blindEvaluate srv k info req hk)
    fun r ⟨h1, h2⟩ => by
    unfold Seeding.wEvaluate
    rcases e : partialInv E.codec.tag (bytesV info.val) with _ | t
    · refine .refuse fun ok => ?_
      obtain ⟨t, -, ht, -⟩ := h1 ok
      exact partialInv_none.1 e ⟨t, ht.symm⟩
    rcases e' : partialInv E.codec.req (bytesV req.val) with _ | rq
    · refine .refuse fun ok => ?_
      obtain ⟨-, rq, -, -, hx⟩ := h1 ok
      exact partialInv_none.1 e' ⟨rq, hx.symm⟩
    · have := h2 t rq (partialInv_some e).symm (wc _) (partialInv_some e').symm
      rw [← id_map (E.Z.lift _)] at this
      exact this.map (f := E.codec.resp) (fun _ => rfl) fun _ _ h => h
  finalize st cs resp hs := WP.spec_mono (R.finalize st cs resp hs) fun r ⟨h1, h2⟩ => by
    unfold Seeding.wFinalize
    rcases e : partialInv E.codec.resp (bytesV resp.val) with _ | rs
    · refine .refuse fun ok => ?_
      obtain ⟨rs, hb⟩ := h1 ok
      exact partialInv_none.1 e ⟨rs, hb.symm⟩
    · exact h2 _ (partialInv_some e).symm
  evaluate ek kid k info input hk := WP.spec_mono (R.evaluate ek kid k info input hk)
    fun r ⟨h1, h2⟩ => by
    unfold Seeding.wPrf
    rcases e : partialInv E.codec.tag (bytesV info.val) with _ | t
    · refine .refuse fun ok => ?_
      obtain ⟨t, -, ht, -⟩ := h1 ok
      exact partialInv_none.1 e ⟨t, ht.symm⟩
    rcases e' : partialInv E.codec.input (bytesV input.val) with _ | x
    · refine .refuse fun ok => ?_
      obtain ⟨-, x, -, hx⟩ := h1 ok
      exact partialInv_none.1 e' ⟨x, hx.symm⟩
    · exact h2 t x (partialInv_some e).symm (partialInv_some e').symm

end Env
end Sylvanite.Impl
