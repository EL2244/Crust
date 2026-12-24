import Sylvanite.Proof.Leak.Final.Defs
import Meta.Fwd
/-! The objects of the API have the shapes of those on which the simulators run. -/
open Aeneas Aeneas.Std Result sylvanite_core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Sylvanite.Leak
abbrev parts (k : keygen.Key) := (k.a, k.body.b, k.body.u, k.body.v, k.mx)

sim_theorem expand_parts : ∀ cx kid kid' (a a' : alloc.vec.Vec U64) (b b' : wire.Body),
  (lenV a, lenV b.b, lenV b.u, lenV b.v) = (lenV a', lenV b'.b, lenV b'.u, lenV b'.v) →
  F (RProd (RVec Top) (RProd (RVec Top) (RProd (RVec Top) (RProd (RVec Top) (RVec (RVec (RVec Top)))))))
    (keygen.expand_key cx kid a b >>= fun k => ok (k.a, k.body.b, k.body.u, k.body.v, k.mx))
    (Tr.seq (Of.sylvanite_core.keygen.expand_key.tr cx kid a b) (keygen.expand_key cx kid a b) fun _ => [.op])
    (Sim.bind (Of.sylvanite_core.keygen.expand_key.sim cx kid' a' b')
      fun k => Sim.prim (ok (k.a, k.body.b, k.body.u, k.body.v, k.mx)) [.op])
end Sylvanite.Leak

namespace Sylvanite.Impl.Code
open Final Leak
set_option maxHeartbeats 400000

theorem len_zeros {α : Type} (x : α) {n : ℕ} (h : n < 2 ^ 32) : lenV (zeros x n) = n := by
  have : n ≤ Usize.max := by simpa [Fits] using fits_of_le (b := List.replicate n 0) (by simpa using h)
  simp [zeros, lenV, this]

theorem lenS_zeros {α : Type} (x : α) {n : ℕ} (h : n < 2 ^ 32) : lenS (zeros x n).deref = n := by
  rw [lenS, deref_val]; exact len_zeros x h

theorem map_of_rel {α β : Type} {R : α → α → Prop} {f : α → β} (h : ∀ a b, R a b → f a = f b) {l l' : List α}
    (r : List.Forall₂ R l l') : l.map f = l'.map f := by
  induction r with
  | nil => rfl
  | cons x _ ih => rw [List.map_cons, List.map_cons, h _ _ x, ih]

theorem lens₃_of {α : Type} {a b : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec α))} (h : RVec (RVec (RVec Top)) a b) :
    lens₃ a = lens₃ b :=
  map_of_rel (fun _ _ h => map_of_rel (fun _ _ h => h.length_eq) h) h

theorem expanded_validate [Hasher] {cx b k} (e : keygen.validate cx b = ok (.Ok k)) : Expanded cx k := by
  unfold keygen.validate at e
  repeat' first
    | (cases Result.ok_injective e; done)
    | (cases Result.ok_injective e; exact ⟨_, _, _, ‹_›⟩)
    | obtain ⟨_, _, e⟩ := bind_eq_ok e
    | split at e

theorem shape_of {cx k} (P : Params) (x : Expanded cx k)
    (h : (lenV k.a, lenV k.body.b, lenV k.body.u, lenV k.body.v) =
      (lenV (zeros 0#u64 (P.n * P.n * P.N)), lenV (zeros 0#u64 (P.n * P.m * P.N)),
        lenV (zeros 0#u64 (P.n * ((P.e + 1) * P.m) * P.N)), lenV (zeros 0#u64 (P.m * ((P.e + 1) * P.m) * P.N)))) :
    shapeKey k = shapeKey (key₀ cx P) := by
  obtain ⟨kid, a, body, e⟩ := x
  have ek : k.a = a ∧ k.body = body := by
    have e := e
    unfold keygen.expand_key at e
    obtain ⟨_, _, e⟩ := bind_eq_ok e
    obtain ⟨_, _, e⟩ := bind_eq_ok e
    cases Result.ok_injective e; exact ⟨rfl, rfl⟩
  rw [ek.1, ek.2] at h
  obtain ⟨b, hb, r⟩ := expand_parts cx kid (.repeat _ 0#u64) a _ body ⟨.repeat _ 0#u64, _, _, _⟩ h (parts k) []
    (by rw [e]; exact bind_tc_ok ..)
  rw [List.append_nil, Tr.seq, pubs_append, (good.sylvanite_core.keygen.expand_key cx kid a body).quiet, e,
    Tr.after_ok] at hb
  obtain ⟨k', e1, e2⟩ := bind_eq_ok hb
  simp only [Sim.prim, bind_tc_ok] at e2
  obtain rfl : parts k'.1 = b := congrArg Prod.fst (Result.ok_injective e2)
  have : key₀ cx P = k'.1 := by
    simp only [key₀]
    erw [e1, value_ok]; rfl
  obtain ⟨r1, r2, r3, r4, r5⟩ := r
  rw [this]
  exact Prod.ext r1.length_eq (Prod.ext r2.length_eq (Prod.ext r3.length_eq (Prod.ext r4.length_eq (lens₃_of r5))))

variable {𝒪 : Bytes → Block} [Hashing 𝒪] {E : Env}

theorem key_shape {k ck} (h : E.KeyRep k ck) (x : Expanded E.cx k) : shapeKey k = shapeKey (key₀ E.cx E.P) := by
  obtain ⟨h1, h2, h3, -, h4, -⟩ := E.wf.num.small
  have b : ∀ a b, a ≤ 16 → b ≤ 32 → a * b * E.P.N < 2 ^ 32 := fun a b ha hb =>
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul ha hb) h1) (by norm_num)
  have w : (E.P.e + 1) * E.P.m ≤ 32 := Nat.mul_le_mul (show _ ≤ 2 by omega) h3
  refine shape_of _ x ?_
  rw [len_zeros _ (b _ _ h2 (by omega)), len_zeros _ (b _ _ h2 (by omega)), len_zeros _ (b _ _ h2 w),
    len_zeros _ (b _ _ h3 w)]
  exact Prod.ext h.a.len (Prod.ext h.b.len (Prod.ext h.u.len h.v.len))

theorem len_ek₀ (E : Env) : lenV (ek₀ E.P).k = E.P.e + 1 :=
  len_zeros _ (by have := E.wf.num.small; omega)

theorem evaluator_shape {ek kid k} (h : E.EkRep ek kid k) :
    shapeEvaluator ⟨E.cx, ek⟩ = shapeEvaluator ⟨E.cx, ek₀ E.P⟩ :=
  Prod.ext rfl (h.k.len.trans (len_ek₀ E).symm)

theorem server_shape {β n} (F : Facts E β n) {a b} (h : SkRel E a b) :
    shapeServer a = shapeServer (server₀ E.cx E.P) := by
  obtain ⟨-, -, -, -, el, ea, hs, -⟩ := h
  have l := F.lengths.loadSk _ _ el
  obtain ⟨h1, h2, h3, -⟩ := E.wf.num.small
  have st : lenV a.key.st = lenV (zeros 0#u64 (E.P.m * E.P.n * E.P.N)) := hs.st.len.trans (len_zeros _
    (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul h3 h2) h1) (by norm_num))).symm
  rw [ea]
  exact Prod.ext rfl (Prod.ext (key_shape hs.key (expanded_sk el)) (Prod.ext st
    (Prod.ext (hs.ek.k.len.trans (len_ek₀ E).symm) (Prod.ext st
      (Prod.ext (l.trans (len_zeros 0#u8 (by norm_num)).symm) rfl)))))

end Sylvanite.Impl.Code
