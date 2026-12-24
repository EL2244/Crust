import Sylvanite.Proof.Impl.ReduceDummyDefs
import Sylvanite.Spec.Lemmas.Traced.LogicMore
/-! The client code with size facts about its values, as the bounds on steps need them. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce ENNReal

namespace Sylvanite.Impl
open Final Cost

/-- Predicates that hold of all values that dummy.rs makes. -/
structure Sizes (cx : params_ctx.Ctx) where
  PK : keygen.Key → Prop
  PT : phash.Tweak → Prop
  PD : dummy.Dummy → Prop
  PS : alloc.vec.Vec U32 → Prop
  load : ∀ O pk k, @dummy.load (Hasher.oracle O) cx pk = .ok (some k) → PK k
  vet : ∀ O pk r k, @dummy.vet (Hasher.oracle O) cx pk r = .ok (some k) → PK k
  stored : ∀ O sh r k, @dummy.stored (Hasher.oracle O) cx sh r = .ok (some k) → PK k
  prepare : ∀ O key info m o tw, @dummy.prepare (Hasher.oracle O) cx key info m o = .ok (some tw) → PT tw
  blind : ∀ O key info tw req d, PK key → info.val.length ≤ 65535 → PT tw →
    @dummy.blind (Hasher.oracle O) cx key info tw = .ok (some (req, d)) → PD d
  pick : ∀ O s, @dummy.pick (Hasher.oracle O) cx = .ok s → PS s

theorem spec_with {α} {m : Result α} {p q : α → Prop} (h : WP.spec m p) (k : ∀ a, m = .ok a → p a → q a) :
    WP.spec m q := by
  obtain ⟨a, e, x⟩ := WP.spec_imp_exists h
  rw [e]; exact (WP.spec_ok _).2 (k a e x)

theorem tweak_short [Hasher] {cx kid info tw} (e : phash.tweak cx kid info = .ok (.Ok tw)) :
    info.val.length ≤ 65535 := by
  by_contra h
  unfold phash.tweak at e
  have l : info.len.val = info.val.length := by simp
  split at e
  · dsimp only at e
    rw [if_pos (by simp only [bne_iff_ne, ne_eq]; scalar_tac)] at e; cases Result.ok_injective e
  · simp only [params.MAX_INPUT_LEN, bind_tc_ok] at e
    rw [if_pos (by scalar_tac)] at e; cases Result.ok_injective e

theorem prepare_short [Hasher] {cx key info m o tw} (e : dummy.prepare cx key info m o = .ok (some tw)) :
    info.val.length ≤ 65535 := by
  unfold dummy.prepare at e
  dsimp only at e
  obtain ⟨i, -, e⟩ := Leak.bind_eq_ok e
  split at e
  · cases Result.ok_injective e
  obtain ⟨b, -, e⟩ := Leak.bind_eq_ok e
  split at e
  · obtain ⟨r, h, e⟩ := Leak.bind_eq_ok e
    cases r with
    | Ok t => exact tweak_short h
    | Err _ => cases Result.ok_injective e
  · cases Result.ok_injective e

theorem rel_with {α β} {R : α → β → Prop} {P : α → Prop} {o o'} (h : Option.Rel R o o') (k : ∀ a, o = some a → P a) :
    Option.Rel (fun a b => R a b ∧ P a) o o' := by
  cases h with
  | none => exact .none
  | some x => exact .some ⟨x, k _ rfl⟩

variable {cx : params_ctx.Ctx} {S : Scheme Bytes (fun _ => Block) ℕ} {L : S.Last} {X : S.ClientSim}
  {E : S.Echo X} {ε : ℝ≥0∞}

/-- The relations of `K`, for values that have the sizes `Z`. -/
noncomputable def ClientCode.refine (K : ClientCode cx S L X E ε) (Z : Sizes cx) : ClientCode cx S L X E ε :=
  { K with
    Key := fun k ck => K.Key k ck ∧ Z.PK k
    Tw := fun tw t h => K.Tw tw t h ∧ Z.PT tw ∧ t.length ≤ 65535
    Dm := fun d st => K.Dm d st ∧ Z.PD d
    Src := fun s x => K.Src s x ∧ Z.PS s
    load := fun O pk => spec_with (K.load O pk) fun _ e ⟨o, a, b⟩ =>
      ⟨o, a, rel_with b fun k x => Z.load O pk k (x ▸ e)⟩
    vet := fun O pk r => spec_with (K.vet O pk r) fun _ e ⟨o, a, b⟩ =>
      ⟨o, a, rel_with b fun k x => Z.vet O pk r k (x ▸ e)⟩
    stored := fun O pk r => spec_with (K.stored O pk r) fun _ e ⟨o, a, b⟩ =>
      ⟨o, a, rel_with b fun k x => Z.stored O pk r k (x ▸ e)⟩
    reference := fun key ck h => K.reference key ck h.1
    prepare := fun O key ck info m o h ho => spec_with (K.prepare O key ck info m o h.1 ho) fun r e x => by
      cases r with
      | none => exact x
      | some tw =>
        obtain ⟨g, a, b⟩ := x
        exact ⟨g, ⟨a, Z.prepare O _ _ _ _ _ e, by simpa [bytesV] using @prepare_short (Hasher.oracle O) _ _ _ _ _ _ e⟩, b⟩
    blind := fun H key ck info tw h hk ht => by
      obtain ⟨p, a, b⟩ := K.blind H key ck info tw h hk.1 ht.1
      refine ⟨p, a, fun H' F n => spec_with (b H' F n) ?_⟩
      rintro r e ⟨o, c, d⟩
      refine ⟨o, c, ?_⟩
      cases d with
      | none => exact .none
      | some y => exact .some ⟨y.1, y.2.1, y.2.2,
          Z.blind _ _ _ _ _ _ hk.2 (by simpa [bytesV] using ht.2.2) ht.2.1 e⟩
    answer := fun O d st h => K.answer O d st h.1
    pick := by
      obtain ⟨p, a, b⟩ := K.pick
      exact ⟨p, a, fun H F => spec_with (b H F) fun r e ⟨s, c, d⟩ => ⟨s, c, d, Z.pick _ _ e⟩⟩
    accepts := fun O d st src s resp h h' => K.accepts O d st src s resp h.1 h'.1
    finish := fun H d st resp h => K.finish H d st resp h.1
    verified := fun O key ck info req h => K.verified O key ck info req h.1 }

end Sylvanite.Impl
