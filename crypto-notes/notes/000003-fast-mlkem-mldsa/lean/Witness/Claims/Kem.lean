import Witness.Claims.Calls
import Witness.Claims.KemInputs
import NistP.Edge.Include
/-! # The contracts of ML-KEM have valid calls and refuse idle functions -/
namespace PQ.Kem.Claims
open Spec Spec.Kem NistP.Edge

variable {K : Keys} {t f : String} {Q : Program} {X : Outside} {Λ : Leak} {P : Params} {μ : Meaning}

local macro "shape" : tactic => `(tactic| simp [PQ.Ready, PQ.given, PQ.results, keygen, encaps, decaps, prepareEk, prepareDk, keygenPrepared, encapsPrepared,
  decapsPrepared, sig, fills, reads, Param.input, Param.output, view_whole, length_cells, length_blank, *] <;>
  and_intros <;> first | exact plain_cells _ | exact plain_blank _ | assumption | exact view_whole ((length_cells _).trans ‹_›))

theorem two {α : Type} : ∀ {l : List α}, l.length = 2 → ∃ x y, l = [x, y]
  | [x, y], _ => ⟨x, y, rfl⟩

theorem made_ek (h : Serves Q X Λ f (prepareEk P K)) {ek} (len : ek.length = ekSize P) (ends : Ends P (seedOf P ek)) (ok : ekValid P ek = true) :
    ∃ x o, Holds (ekRoom P) (K.ek P) x o ∧ K.Ek P ek o ∧ Gives Q X Λ f 1 ∧ (Silent Q X Λ f → x = blank (ekRoom P)) := by
  obtain ⟨v, c, g, s, r, ⟨o, e, n, lt, rfl, -, one, p⟩ | ⟨-, bad⟩⟩ := h.run (c := [blank (ekRoom P), cells ek]) (ins := [ek]) (by shape) (by shape) ends
  · obtain ⟨x, y, rfl, k⟩ := held r e
    rw [last, little_word lt] at one
    exact ⟨x, o, k, by simpa using p, one ▸ g n rfl, fun q => (List.cons.inj (s q)).1⟩
  · exact (bad ok).elim

theorem made_dk (h : Serves Q X Λ f (prepareDk P K)) {dk} (len : dk.length = dkSize P) (ends : Ends P (seedOf P (ekOf P dk)))
    (ok : dkValid P dk = true) :
    ∃ x o, Holds (dkRoom P) (K.dk P) x o ∧ K.Dk P dk o ∧ Gives Q X Λ f 1 ∧ (Silent Q X Λ f → x = blank (dkRoom P)) := by
  obtain ⟨v, c, g, s, r, ⟨o, e, n, lt, rfl, -, one, p⟩ | ⟨-, bad⟩⟩ := h.run (c := [blank (dkRoom P), cells dk]) (ins := [dk]) (by shape) (by shape) ends
  · obtain ⟨x, y, rfl, k⟩ := held r e
    rw [last, little_word lt] at one
    exact ⟨x, o, k, by simpa using p, one ▸ g n rfl, fun q => (List.cons.inj (s q)).1⟩
  · exact (bad ok).elim

theorem used_ek (h : Serves Q X Λ f (encapsPrepared P K)) {x o ek} (k : Holds (ekRoom P) (K.ek P) x o) (e : K.Ek P ek o) (pos : 0 < ctSize P) :
    (encapsPrepared P K).Valid Q ∧ ¬Silent Q X Λ f ∧ ∃ s c, ∀ ek, K.Ek P ek o → Encaps P ek (zeros 32) s c := by
  obtain ⟨k1, k2, k3, -⟩ := k
  have a : PQ.Ready (encapsPrepared P K).sig.params [blank (ctSize P), blank 32, x, cells (zeros 32)] := by shape
  have b : PQ.given (encapsPrepared P K).sig.params [blank (ctSize P), blank 32, x, cells (zeros 32)] = (o ++ [zeros 32]).map cells := by shape
  have p : (encapsPrepared P K).pre (o ++ [zeros 32]) := ⟨ek, by simpa using e⟩
  obtain ⟨v, c, -, s, -, ⟨w, e, post⟩ | ⟨-, bad⟩⟩ := h.run a b p
  · exact ⟨.of Q (like_refl _) a b p, fun q => untouched pos (s q ▸ e), _, _, fun ek e => by simpa using post ek (by simpa using e)⟩
  · exact bad.elim

theorem used_dk (h : Serves Q X Λ f (decapsPrepared P K)) {x o dk c} (k : Holds (dkRoom P) (K.dk P) x o) (e : K.Dk P dk o) (len : c.length = ctSize P) :
    (decapsPrepared P K).Valid Q ∧ ¬Silent Q X Λ f ∧ ∃ s, ∀ dk, K.Dk P dk o → Decaps P dk c s := by
  obtain ⟨k1, k2, k3, -⟩ := k
  have a : PQ.Ready (decapsPrepared P K).sig.params [blank 32, cells c, x] := by shape
  have b : PQ.given (decapsPrepared P K).sig.params [blank 32, cells c, x] = (c :: o).map cells := by shape
  obtain ⟨v, c, -, s, -, ⟨w, r, post⟩ | ⟨-, bad⟩⟩ := h.run a b ⟨dk, e⟩
  · exact ⟨.of Q (like_refl _) a b ⟨dk, e⟩, fun q => untouched (by decide) (s q ▸ r), _, post⟩
  · exact bad.elim

/-- What holds of a function of a served interface. -/
def Real (Q : Program) (X : Outside) (Λ : Leak) (f : String) (μ : Meaning) : Prop :=
  μ.Valid Q ∧ ¬Silent Q X Λ f ∧ (μ.sig.status = true → Gives Q X Λ f 0 ∧ Gives Q X Λ f 1)

theorem functions_real (hP : P ∈ sets) {name : String → String} (h : ∀ e ∈ functions P K, Serves Q X Λ (name e.1) e.2) :
    ∀ e ∈ functions P K, Real Q X Λ (name e.1) e.2 := by
  simp only [functions, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at h ⊢
  obtain ⟨kg, en, de, pe, pd, kp, ep, dp⟩ := h
  obtain ⟨-, lek, -, -, lct, pos⟩ := inputs P hP
  have e0 := (lek [] (by decide)).1
  have e1 := (lek [1] (by decide)).1
  have e2 := (lek [255, 255] (by decide)).1
  have c0 := lct 0 (by decide)
  have good (z) := dk_parts P (length_H (ekWith P [])) (show (zWith z).length = 32 from rfl)
  have d0 := (good 0).1
  have d1 := (dk_parts P (h := zeros 32) (z := zeros 32) rfl rfl).1
  clear lek lct
  obtain ⟨x, o, hx, ho, gx, sx⟩ := made_ek pe e0 (ek_ends hP (by decide)) (ek_valid hP (by decide))
  obtain ⟨y, u, hy, hu, gy, sy⟩ := made_dk pd d0 (dk_ends hP (length_H _) rfl) (dk_valid P rfl)
  obtain ⟨a1, a2, s, c, a3⟩ := used_ek ep hx ho pos
  have b := fun c l => used_dk (c := c) dp hy hu l
  refine ⟨?_, ?_, ?_, ⟨?_, fun q => ?_, fun _ => ⟨?_, gx⟩⟩, ⟨?_, fun q => ?_, fun _ => ⟨?_, gy⟩⟩, ?_, ⟨a1, a2, nofun⟩, (b _ c0).1, (b _ c0).2.1, nofun⟩
  · have := writes kg (c := [blank (dkSize P), cells (zeros 64)]) (ins := [zeros 64]) rfl (Nat.succ_pos _) (by shape) (by shape) (seed_ends hP) id
    exact ⟨this.1, this.2.1, nofun⟩
  · have := writes en (c := [blank 32, cells (ekWith P []), cells (zeros 32)]) (ins := [ekWith P [], zeros 32]) rfl pos (by shape) (by shape)
      (ek_ends hP (by decide)) (· (ek_valid hP (by decide)))
    obtain ⟨w, n, len, lt, ⟨-, one, -⟩, g⟩ := this.2.2 rfl
    obtain ⟨_, _, rfl⟩ := two len
    cases lt.symm.trans one
    exact ⟨this.1, this.2.1, fun _ => ⟨refuses en (c := [blank (ctSize P), blank 32, cells (ekWith P [255, 255]), cells (zeros 32)])
      (ins := [ekWith P [255, 255], zeros 32]) (by shape) (by shape) (ek_ends hP (by decide)) fun _ p => ek_invalid hP p.1, g⟩⟩
  · have := writes de (c := [cells (ctWith P 0), cells (dkWith P (H (ekWith P [])) (zWith 0))])
      (ins := [ctWith P 0, dkWith P (H (ekWith P [])) (zWith 0)]) rfl (by decide) (by shape) (by shape)
      (dk_ends hP (length_H _) rfl) (· (dk_valid P rfl))
    obtain ⟨w, n, len, lt, ⟨-, one, -⟩, g⟩ := this.2.2 rfl
    obtain ⟨_, rfl⟩ := List.length_eq_one_iff.1 len
    cases lt.symm.trans one
    exact ⟨this.1, this.2.1, fun _ => ⟨refuses de (c := [blank 32, cells (ctWith P 0), cells (dkWith P (zeros 32) (zeros 32))])
      (ins := [ctWith P 0, dkWith P (zeros 32) (zeros 32)]) (by shape) (by shape) (dk_ends hP rfl rfl) fun _ p => dk_invalid hP p.1, g⟩⟩
  · exact .of Q (c := [blank (ekRoom P), cells (ekWith P [])]) (ins := [ekWith P []]) (like_refl _) (by shape) (by shape) (ek_ends hP (by decide))
  · obtain ⟨x', o', hx', ho', -, sx'⟩ := made_ek pe e1 (ek_ends hP (by decide)) (ek_valid hP (by decide))
    cases (sx q).trans (sx' q).symm
    cases hx.same hx'
    exact encaps_differ hP (a3 _ ho) (a3 _ ho')
  · exact refuses pe (c := [blank (ekRoom P), cells (ekWith P [255, 255])]) (ins := [ekWith P [255, 255]]) (by shape) (by shape)
      (ek_ends hP (by decide)) fun _ p => ek_invalid hP p.1
  · exact .of Q (c := [blank (dkRoom P), cells (dkWith P (H (ekWith P [])) (zWith 0))]) (ins := [dkWith P (H (ekWith P [])) (zWith 0)])
      (like_refl _) (by shape) (by shape) (dk_ends hP (length_H _) rfl)
  · obtain ⟨y', u', hy', hu', -, sy'⟩ := made_dk pd (good 1).1 (dk_ends hP (length_H _) rfl) (dk_valid P rfl)
    cases (sy q).trans (sy' q).symm
    cases hy.same hy'
    exact decaps_differ hP fun c hc => let ⟨s, k⟩ := (b _ ((inputs P hP).2.2.2.2.1 c hc)).2.2; ⟨s, by simpa using ⟨k _ hu, k _ hu'⟩⟩
  · exact refuses pd (c := [blank (dkRoom P), cells (dkWith P (zeros 32) (zeros 32))]) (ins := [dkWith P (zeros 32) (zeros 32)])
      (by shape) (by shape) (dk_ends hP rfl rfl) fun _ p => dk_invalid hP p.1
  · have := writes kp (c := [blank (dkRoom P), cells (zeros 64)]) (ins := [zeros 64]) rfl (Nat.succ_pos _) (by shape) (by shape) (seed_ends hP) id
    exact ⟨this.1, this.2.1, nofun⟩

/-- Every function has a valid call and writes results; those with a status return both 0 and 1. -/
theorem real (h : Served (api K t) Q X Λ) (a : api K t f μ) : Real Q X Λ f μ := by
  obtain ⟨s, hs, e, he, rfl, rfl⟩ := a
  exact functions_real (name := fun e => "fastpq_mlkem" ++ s.1 ++ "_" ++ e ++ "_" ++ t) (by clear he; revert s; decide)
    (fun e he => h _ _ ⟨s, hs, e, he, rfl, rfl⟩ _ (like_refl _)) e he

theorem demanding (K t) : Demanding (api K t) := fun f μ a => by
  refine ⟨?_, fun _ _ _ s => .inl (real s a).2.1⟩
  obtain ⟨s, -, e, -, rfl, -⟩ := a
  simp only [String.append_assoc]; exact unreserved (by decide +kernel) _

theorem keygen_mem (K t) : api K t ("fastpq_mlkem512_keygen_" ++ t) (keygen p512) :=
  ⟨_, List.mem_cons_self, _, List.mem_cons_self, rfl, rfl⟩

theorem empty_build (K a64 t) : ¬Build.Proved ⟨a64, [], ⟨[], []⟩⟩ fun _ : Perm => api K t :=
  (demanding K t).build (keygen_mem K t) (.inr ⟨rfl, nofun⟩)

theorem empty_port (K t) : ¬Port.Proved ⟨[], []⟩ fun _ : Perm => api K t := (demanding K t).port (keygen_mem K t) (.inr rfl)

c_program idle "" "idle_kem.c"

/-- Each function of the file is refused on its own, whatever the other functions do. -/
theorem idle_text {B : Build} {F} (m : (f, F) ∈ idle.funcs) :
    (B.text.funcs.lookup f = some F → ¬B.Proved fun _ : Perm => api K "avx2") ∧
      (Q.funcs.lookup f = some F → ¬Port.Proved Q fun _ : Perm => api K "avx2") :=
  have i : ∀ e ∈ idle.funcs, e.2.body = .unset ∨ e.2.body = .ret (.num 0) ∨ e.2.body = .ret (.num 1) := by decide +kernel
  have i : Idle F := (i _ m).imp_right (·.elim (⟨0, ·⟩) (⟨1, ·⟩))
  have named : ∀ e ∈ idle.funcs, e.1 ∈ (functions p768 K).map fun x => "fastpq_mlkem" ++ "768" ++ "_" ++ x.1 ++ "_" ++ "avx2" := by
    simp only [functions, List.map]; decide +kernel
  let ⟨x, hx, e⟩ := List.mem_map.1 (named _ m)
  have a : api K "avx2" f x.2 := ⟨("768", p768), by decide, x, hx, e.symm, rfl⟩
  ⟨fun e => (demanding K _).build a (.inl ⟨F, e, i⟩), fun e => (demanding K _).port a (.inl ⟨F, e, i⟩)⟩

end PQ.Kem.Claims
