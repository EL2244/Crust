import Sponge.FullFace
import Sponge.Hash
import Small.GlueHook
/-! The hash functions as lumps. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
open Sponge (sponge firstBlock keccakF)
variable {D : Data} {S : Source} {vec : Proc → Option (Fn × (Dyn → Processor.K Unit))} {π : Sponge.St → Sponge.St} {k : Nat}
  {c : Call} {s0 : State} {ins : List Bytes} {N : Next}

theorem core_ok (hS : S.Ok) : S.core.Ok :=
  ⟨fun x hx => hS.keys x (List.mem_append_right _ (by simpa [Source.core] using hx)), nofun, nofun, hS.inner, hS.quiet⟩
theorem core_data (h : D.Ok vec S) : D.Ok vec S.core :=
  ⟨h.two, nofun, h.hfns, h.stubs, h.hooks, nofun, h.hashers,
    fun x hx => h.tabs x (List.mem_append_right _ (by simpa [Source.core] using hx)), nofun⟩
theorem unlump (hN : ∀ s n l s', N s n l s' → NoHash l) {G n s u s'} (h : Steps (lump N G) n s u s') :
    ∃ v, Steps N n s v s' ∧ (∀ d p o, u.head? ≠ some (.hash d p o)) ∧ replace G u = v := by
  induction h with
  | refl s => exact ⟨[], .refl s, nofun, rfl⟩
  | step a _ ih =>
    obtain ⟨v, i1, i2, i3⟩ := ih
    rcases a with a | ⟨w, x, p, o, rfl, a⟩
    · obtain ⟨j1, j2⟩ := replace_plain G (hN _ _ _ _ a) i2
      exact ⟨_, .step a i1, j1, by rw [j2, i3]⟩
    · exact ⟨_, a.trans i1, nofun, by simp only [List.cons_append, List.nil_append, replace, i3]⟩
theorem relump {N' F : Next} {m0 i a G d p o vs fp s s'}
    (h : Runs c N' F m0 i (fun _ => hookLeak c.P.code a) true vs fp s [.leak vs, .hash d p o] false none s')
    (hs : ∀ n m m' w, Steps N' n m [.leak w, .hash d p o] m' →
      Steps N n m ((G d w).map .leak) m' ∨ d = .shake128 ∧ p.length ≠ 3 ∧ 168 ≤ p.sum) :
    Runs c (lump5 N) F m0 i (fun _ => hookLeakIn G d c.P.code a) true vs fp s [.leak vs, .hash d p o] false none s' := by
  intro sp ra up m en far
  obtain ⟨n, u, m', a1, a2, a3⟩ := h sp ra up m en far
  simp only [Bool.false_and, Bool.false_eq_true, if_false] at a3
  have y : Turns (K.get fun v => Tr.put ((c.P.code + a) :: ra :: fp :: sp :: v) (K.get fun _ => .done)) [.leak vs, .hash d p o]
      ([.leak ((c.P.code + a) :: ra :: fp :: sp :: vs), .hash d p o] : Events) .done :=
    Turns.get_leak vs (Turns.put _ (Turns.get_mark (k := fun _ => .done) (fun _ h => nomatch h) (.refl _)))
  have e : u = [.leak ((c.P.code + a) :: ra :: fp :: sp :: vs), .hash d p o] := (a3.2.2 .done fun _ => .done).last.symm.trans y.last
  subst e
  refine ⟨n, _, m', a1, .inl ((Steps.step (.inr ⟨d, p, o, _, rfl, hs _ _ _ _ a2.steps⟩) (.refl _)).cast rfl (List.append_nil _)), ?_⟩
  simp only [Bool.false_and, Bool.false_eq_true, if_false]
  refine ⟨a3.1, a3.2.1, fun ex κ => ?_⟩
  show Turns (K.get fun v => K.get fun _ => puts (G d ((c.P.code + a) :: ra :: fp :: sp :: v)) κ) _ _ _
  exact Turns.get_leak vs (Turns.get_mark (k := fun _ => puts (G d ((c.P.code + a) :: ra :: fp :: sp :: vs)) κ)
    (fun _ h => by cases h) (turns_puts _ κ))
theorem five_short (π) {d : Dom} {x : Bytes} (h : ¬(d = .shake128 ∧ 168 ≤ x.length)) (n : Nat) :
    stream (sponge π) d x n = stream (Sponge.Five.sponge π) d x n := by
  have e : ∀ j, sponge π (d, x, j) = Sponge.Five.sponge π (d, x, j) := fun j => (if_neg h).symm
  simp only [stream, e]
theorem hook_runs5 (hS : S.Ok) (h : D.Ok vec S) (hK : D.Keyed S k) (hR : c.Ready s0 ins) (hT : c.T = D.T) (hI : c.I = D.imageOn k)
    (hi' : c.ideal = true) (F : Next) (hN : Covers { c with I := D.imageAt k, ideal := true } N)
    (hP : ∀ i, D.tbl kf = some i → Permuting π c N F s0.mem i) (hQ : ∀ s n l s', N s n l s' → NoHash l)
    (hπ : π firstBlock = keccakF firstBlock) {f a n : Nat} {d : Dom} (hk : D.hook f = some (a, d, n)) {i : Info}
    (hi : D.tbl f = some i) (P) (vs : List Nat) (fp : Nat) (s : Ir.St) (r) (e : hook (c.env (Sponge.Five.sponge π) P) d n vs s = some r) :
    Runs c (lump5 N) F s0.mem i (fun _ => hookLeakIn (D.spongeOn S k) d c.P.code a) true vs fp s r.1 r.2.1 none r.2.2 := by
  have e' := e
  simp only [hook, Call.env, Option.bind_eq_bind, Option.bind_eq_some_iff] at e'
  obtain ⟨u, e0, parts, e1, e2⟩ := e'
  have hm := lookup_mem hk
  by_cases z : d = .shake128 ∧ 168 ≤ parts.flatten.length
  · have ok := List.all_eq_true.1 h.hooks _ hm
    simp only [hi, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Option.any_some] at ok
    obtain ⟨⟨⟨⟨⟨-, o1⟩, -⟩, -⟩, o2⟩, ⟨o3, o4⟩, o5⟩ := ok
    have w := hook_runs (F := F) hR (hT ▸ h.two) hi' (i := i) (by
      rw [hI, o3]; simp only [Data.imageOn, List.lookup_append, o1, Option.some_or])
      (by rw [hI, o3]; exact (length_unpack D.parts).symm ▸ o2) ⟨o4, o5⟩ P vs fp s r e
    cases e2
    rw [o3] at w
    refine relump w fun _ _ _ _ _ => .inr ⟨z.1, ?_, by rw [← List.length_flatten]; exact z.2⟩
    rw [(mapM_bytes e1).1, List.length_map, List.length_map, List.length_range]
    exact hK.three _ hm z.1
  · have e3 : hook (c.env (sponge π) P) d n vs s = some r := by
      simp only [hook, Call.env, Option.bind_eq_bind, Option.bind_eq_some_iff]
      exact ⟨u, e0, parts, e1, by rw [five_short π z]; exact e2⟩
    have w := sponge_runs_on (core_ok hS) (core_data h) hK.perm hR hT hI F hN hP
      (fun n s u s' a b => (a.noHash hQ).words b) (fun _ => hπ) hk hi P vs fp s r e3
    cases e2
    refine relump w fun _ _ _ _ a => .inl ?_
    obtain ⟨v, b1, -, b2⟩ := unlump hQ a
    rw [← b2] at b1
    simp only [replace, List.append_nil] at b1
    exact b1
end Small
