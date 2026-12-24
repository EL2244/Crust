import Selection.Proof.Sdith.Leaves
/-! `Rec` and the bijection. -/
namespace Selection.Sdith
open Faest Faest.Enum Seeds
open Faest.Prog hiding pure bind
open Eval (ev ev_bind ev_pure)
variable {P : Params}

def Masked.ofTriple (x : Vector (Word 1144) (P.tau - 1) × Word 144 × Word 616) : Masked P := ⟨x.1, x.2.1, x.2.2⟩

theorem Masked.ofTriple_inj (a b : Vector (Word 1144) (P.tau - 1) × Word 144 × Word 616)
    (h : Masked.ofTriple a = Masked.ofTriple b) : a = b := by
  obtain ⟨_, _, _⟩ := a; obtain ⟨_, _, _⟩ := b; cases h; rfl

instance : Enum (Masked P) :=
  ⟨elems.map Masked.ofTriple, nodup_map_of_inj nodup Masked.ofTriple_inj,
    fun y => List.mem_map.2 ⟨(y.aux, y.plain, y.wit), complete _, rfl⟩⟩

theorem avg_masked (g : Masked P → Rat) :
    avg g = avg fun aux => avg fun plain => avg fun wit => g ⟨aux, plain, wit⟩ := by
  rw [← avg_bij Masked.ofTriple Masked.ofTriple_inj (fun y => ⟨(y.aux, y.plain, y.wit), rfl⟩), avg_prod]
  exact avg_congr fun _ => avg_prod _

theorem card_answers : card (Vector (Blocks 128 9) P.tau) = card (Masked P × Vector K 3 × Vector (BitVec 8) P.tau) := by
  rw [card_prod, ← card_eq_of_bij Masked.ofTriple Masked.ofTriple_inj fun y => ⟨(y.aux, y.plain, y.wit), rfl⟩]
  simp only [card_prod, card_vector, card_bitVec, card_gf, ← Nat.pow_mul, ← Nat.pow_add]
  congr 1
  have := tau_pos P
  omega

variable (f : Fns P) (pk : PK) (w : Vector K 5) (salt : Block) (i : Indices P) (z : List Block) (c : Vector Com P.tau)

abbrev signed (θ : Vector (Blocks 128 9) P.tau) : Pub P × Vector K 4 :=
  ev (S := O P) f (preWith pk w salt (openingOf i z c θ))

abbrev rebuilt (y : Masked P) (free : Vector K 3) : Pub P × Vector K 4 :=
  ev (S := O P) f (recompute pk salt i z c y free)

def freeOf (a : Vector K 4) : Vector K 3 := #v[a[1], a[2], a[3]]

def answers (θ : Vector (Blocks 128 9) P.tau) : Masked P × Vector K 3 × Vector (BitVec 8) P.tau :=
  ((signed f pk w salt i z c θ).1.masked, freeOf (signed f pk w salt i z c θ).2, θ.map (·[8].extractLsb' 120 8))

theorem signed_eq (θ) : signed f pk w salt i z c θ =
    let l := leavesOf f salt i z c θ
    let pub := signerPub f pk salt (l.map commitment) w (rOf l)
    (pub, alphas (fOf f pub) w (uOf P (rOf l)) ((vOf P (rOf l)).getD · 0)) := by
  rw [signed, preWith, ev_bind, ev_prove]

theorem rebuilt_pub (y free free') : (rebuilt f pk salt i z c y free).1 = (rebuilt f pk salt i z c y free').1 := by
  simp only [rebuilt, ev_recompute]
theorem rebuilt_masked (y free) : (rebuilt f pk salt i z c y free).1.masked = y := by
  simp only [rebuilt, ev_recompute, verifierPub, pubOf]
theorem rebuilt_salt (y free) : (rebuilt f pk salt i z c y free).1.salt = salt := by
  simp only [rebuilt, ev_recompute, verifierPub, pubOf]
theorem freeOf_mk (a : K) (free : Vector K 3) : freeOf #v[a, free[0], free[1], free[2]] = free := by
  ext k hk : 1
  match k, hk with
  | 0, _ | 1, _ | 2, _ => rfl
theorem rebuilt_free (y free) : freeOf (rebuilt f pk salt i z c y free).2 = free := by
  simp only [rebuilt, ev_recompute, freeOf_mk]
theorem rebuilt_coms (y free) (e : Fin P.tau) :
    (rebuilt f pk salt i z c y free).1.coms[i.get e * P.tau + e]? = some c[e] := by
  simp only [rebuilt, ev_recompute, verifierPub, pubOf]
  rw [Vector.getElem?_eq_getElem (place_lt e.isLt (get_lt i e)), Vector.getElem_map,
    leaf_hidden _ _ _ _ _ _ e.isLt, commitment_leafOf]
  rfl
theorem signed_pk (θ) : (signed f pk w salt i z c θ).1.pk = pk := by simp only [signed_eq, signerPub, pubOf]

theorem rebuilt_signed_pub (θ free) :
    (rebuilt f pk salt i z c (signed f pk w salt i z c θ).1.masked free).1 = (signed f pk w salt i z c θ).1 := by
  simp only [rebuilt, ev_recompute, signed_eq]
  rw [coms_eq f salt i z c _ θ, pub_eq _ _ _ _ _ (sameOpen f salt i z c _ θ)]

theorem eq_of_first {a : Vector K 4} {x : K} (h : x = a[0]) :
    #v[x, (freeOf a)[0], (freeOf a)[1], (freeOf a)[2]] = a := by
  ext k hk : 1
  match k, hk with
  | 0, _ => exact h
  | 1, _ | 2, _ | 3, _ => rfl

theorem rec_of_signer (hk : KeyPair f pk w) (θ) :
    rebuilt f pk salt i z c (signed f pk w salt i z c θ).1.masked (freeOf (signed f pk w salt i z c θ).2) =
      signed f pk w salt i z c θ := by
  refine Prod.ext (rebuilt_signed_pub ..) ?_
  have hF : (fOf f (signed f pk w salt i z c θ).1).eval id (lift (witness w)) = 0 := by
    rw [fOf, signed_pk]; exact eval_witness hk _
  simp only [rebuilt, ev_recompute, signed_eq] at hF ⊢
  rw [coms_eq f salt i z c _ θ, pub_eq _ _ _ _ _ (sameOpen f salt i z c _ θ), signerPub_masked]
  exact eq_of_first (OnLine.first (q_eq (sameOpen f salt i z c _ θ)) hF (delta_ne_zero i) rfl)

theorem answers_inj (θ θ') (h : answers f pk w salt i z c θ = answers f pk w salt i z c θ') : θ = θ' := by
  simp only [answers, Prod.mk.injEq] at h
  obtain ⟨hm, hf, hd⟩ := h
  have hpub : (signed f pk w salt i z c θ).1 = (signed f pk w salt i z c θ').1 := by
    rw [← rebuilt_signed_pub f pk w salt i z c θ 0, hm, rebuilt_signed_pub]
  simp only [signed_eq] at hm hf hpub
  rw [hpub] at hf
  rw [signerPub_masked, signerPub_masked, coms_eq f salt i z c θ θ'] at hm
  obtain ⟨haux, hp, hw⟩ := Masked.mk.inj hm
  rw [haux] at hp
  have hq : OnLine _ _ _ _ := q_eq (sameOpen f salt i z c θ θ)
  rw [haux] at hq
  have hu := hq.inj (q_eq (sameOpen f salt i z c θ θ')) (delta_ne_zero i) hw hp rfl rfl hf
  ext e he : 1
  have hs : total P.N (rOf (leavesOf f salt i z c θ) e) = total P.N (rOf (leavesOf f salt i z c θ') e) := by
    by_cases h0 : e = 0
    · subst h0; exact hu
    · have := congrArg (uOf P (rOf (leavesOf f salt i z c θ')) + ·.getD (e - 1) 0) haux
      simpa only [aux_getD _ he h0, hu, ← GF.add_assoc, GF.add_self, GF.zero_add] using this
  have := total_cancel (get_lt i e) (sameOpen f salt i z c θ θ' e he) hs
  rw [rOf_eq _ he (get_lt i e), rOf_eq _ he (get_lt i e), leaf_hidden _ _ _ _ _ _ he, leaf_hidden _ _ _ _ _ _ he] at this
  exact stream_inj this (by simpa using congrArg (·[e]) hd)

theorem recOfSigner : RecOfSigner := by
  intro P f pk w salt i z c θ pub a hk h
  rw [yields_iff (det_preWith ..)] at h
  rw [yields_iff (det_recompute ..)]
  have := rec_of_signer f pk w salt i z c hk θ
  rwa [signed, h] at this

theorem recCopies : RecCopies := by
  intro P f pk salt i z c y free free' pub a pub' a' h h'
  rw [yields_iff (det_recompute ..)] at h h'
  have h1 := rebuilt_pub f pk salt i z c y free free'
  have h2 := rebuilt_masked f pk salt i z c y free
  have h3 := rebuilt_free f pk salt i z c y free
  have h4 := rebuilt_coms f pk salt i z c y free
  simp only [rebuilt, h, h'] at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

theorem streamsBijective : StreamsBijective := by
  intro P f pk w salt i z c y free dropped Gives
  have iff θ : Gives θ ↔ answers f pk w salt i z c θ = (y, free, dropped) := by
    simp only [Gives, yields_iff (det_preWith ..), answers, Prod.mk.injEq]
    constructor
    · rintro ⟨pub, a, h, h1, h2, h3⟩
      simp only [signed, h]; exact ⟨h1, h2, h3⟩
    · exact fun h => ⟨_, _, rfl, h⟩
  obtain ⟨θ, hθ⟩ := surj_of_inj_card card_answers (answers_inj f pk w salt i z c) (y, free, dropped)
  exact ⟨θ, (iff θ).2 hθ, fun θ' h => answers_inj f pk w salt i z c _ _ (((iff θ').1 h).trans hθ.symm)⟩

end Selection.Sdith
