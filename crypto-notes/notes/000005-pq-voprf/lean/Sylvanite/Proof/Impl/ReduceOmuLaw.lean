import Sylvanite.Proof.Impl.ReduceOmuKey
import Sylvanite.Proof.Impl.ReduceOmuPub
import Sylvanite.Proof.Math.Cost.Main
/-! The law of the driven machine is that of `Cost.play` on the key that it builds. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce Matrix Function

set_option linter.unusedSectionVars false

namespace Sylvanite

theorem Comp.Bound.eq_some {Q α} {R : Q → Type} {w : Q → ℕ} {c : Comp Q R (Option α)} {n p}
    (h : c.Bound w n p) (hp : ∀ a, p a → a.isSome) (d : α) : c = some <$> ((·.getD d) <$> c) := by
  induction c generalizing n with
  | pure a => obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.1 (hp a h); rfl
  | query q k ih => exact congrArg _ (funext fun r => ih r (h.2 r))
  | sample d k ih => exact congrArg _ (funext fun r => ih r (h r))

/-- A cost in `v` bounds the weight in `u`, if `u` is at most `v` wherever `w` allows a call at all. -/
theorem Comp.Bound.guard {Q α} {R : Q → Type} {w v u : Q → ℕ} {c : Comp Q R α} {l n p}
    (h : c.Bound w l p) (hv : c.Cost v n) (hu : ∀ q, w q ≤ l → u q ≤ v q) : c.Bound u n p := by
  induction c generalizing l n with
  | pure a => exact h
  | query q k ih =>
    obtain ⟨h1, h2⟩ := hv.of_query
    have := hu q h.1
    exact ⟨by omega, fun r => (ih r (h.2 r) (h2 r) fun q e => hu q (by omega)).mono (by omega) fun _ h => h⟩
  | sample d k ih => exact fun b => ih b (h b) (hv.of_sample b) hu

namespace Impl
open Params Hash Cost Nizk Consts Seeding Final _root_.Sylvanite.Comp
variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P} {e : ℕ} [NeZero e] {b₀ : ZMod P.q}
  [Fact (Irreducible (Polynomial.X ^ e - Polynomial.C b₀))] [Fintype (Kx e b₀)]
  {c : ClientCfg P (Kx e b₀)} {kc : KeyCfg P} {wf : Ctx.WF cx C} {h : C.Fits} {f : ProofFits c kc}
  (F : Links wf h f) (cf : omu.Conf)
  {X : Type} {RX : X → Type} (dec : List Bytes → Option X) (enc : ∀ x, RX x → List Bytes) (Gx : ∀ x, RX x)
  (A : Bytes → timed.Adv (WOQ (C.full c kc)) WOR (Option (WForgery (C.full c kc))))

/-- The forger, with an empty forgery where it refuses. -/
def settled {S : Suite} (A : Bytes → timed.Adv (WOQ S) WOR (Option (WForgery S))) : Adv S :=
  fun pk => (·.getD ([], [])) <$> A pk

variable (cx) in
/-- What follows the first call of the machine. -/
noncomputable def rest (o : Option ((omuProgram cf cx).σ × List Bytes)) : Upper X RX (Option Bool) :=
  o.elim (Pure.pure none) (cont cx cf dec enc (S := C.full c kc) encD A)

variable (cx) in
/-- The machine before the table is compiled. -/
noncomputable def upper (x : List Word) : Upper X RX (Option Bool) :=
  (tableEnv (omuProgram cf cx) dec enc).go (omuProgram cf cx) Env.fuel .Fresh false (0#u8, []) x >>=
    rest cx cf dec enc A

theorem omuMachine_eq (x) : omuMachine (S := C.full c kc) encD dec enc cf cx x A =
    (upper cx cf dec enc A x).compile :=
  congrArg Upper.compile (by
    rw [Env.drive, Env.andThen, _root_.map_bind, upper]
    congr 1; funext o; rcases o with _ | o
    · rfl
    · simp only [rest, cont, Option.elim]; congr 2; funext ⟨a, s⟩; cases a <;> cases s <;> rfl)

variable {cf dec enc A} {l qE : ℕ}
  (hW : ∀ pk, (omuCodec (S := C.full c kc) encD).Writes (omuOut (S := C.full c kc) encD) (A pk) l)
  (hE : ∀ pk, Model.Calls (A pk) WOQ.wE qE)
include hW

theorem eq_settled (pk) : A pk = some <$> settled A pk :=
  Comp.Bound.eq_some (hW pk) (by rintro _ ⟨x, rfl, -⟩; rfl) _

include hE in
theorem tame_bound (pk) : (A pk).Bound wServe qE fun a => ∃ x, a = some x ∧ ShortOut x := by
  refine (Comp.Bound.guard (hW pk) (hE pk) ?_).mono le_rfl ?_
  · have k : ∀ m : List Bytes, (open Classical in if Cost.Short m then size m else l + 1) ≤ l →
        ∀ b ∈ m, b.length < 2 ^ 31 := fun m e => by
      split at e
      exacts [‹Cost.Short m›.2, by omega]
    rintro ((n | b) | ⟨i, r⟩ | ⟨i, x, y⟩) e
    · exact le_rfl
    · exact (if_pos (k _ e b (by simp [omuCodec]))).le
    · exact (if_pos ⟨k _ e i (by simp [omuCodec]), k _ e r (by simp [omuCodec])⟩).le
    · exact (if_pos ⟨k _ e i (by simp [omuCodec]), k _ e x (by simp [omuCodec])⟩).le
  · rintro _ ⟨x, rfl, s, -⟩
    exact ⟨x, rfl, (s (4#u8, [x.1]) (by simp [omuOut])).2 _ (by simp), fun io hio =>
      (s (5#u8, [io.1, encD io.2]) (by simp only [omuOut, List.cons_append, List.mem_cons, List.mem_append, List.mem_map]; exact .inr (.inl ⟨io, hio, rfl⟩))).2 _ (by simp)⟩

include hE in
theorem settled_bound (pk) : (settled A pk).Bound wServe qE ShortOut :=
  (tame_bound hW hE pk).map _ (by rintro _ ⟨x, rfl, s⟩; exact s)

theorem rest_eq (s m) : rest cx cf dec enc A (some (s, m)) =
    Option.map (fun r => !(r.getLastD []).isEmpty) <$> (do
      let (a, s) ← (settled A (m.headD [])).sim ((tableEnv (omuProgram cf cx) dec enc).serve
        (omuProgram cf cx) (omuCodec (S := C.full c kc) encD)) (some s)
      s.elim (Pure.pure none) ((tableEnv (omuProgram cf cx) dec enc).feed (omuProgram cf cx)
        (omuOut (S := C.full c kc) encD a))) := by
  rw [rest, Option.elim]
  unfold cont
  rw [eq_settled hW, sim_map, bind_map_left]
  congr 2; funext ⟨a, s⟩; cases s <;> rfl

omit hW in
theorem short_out {S : Suite} {o : S.H.Out → Bytes} (ho : ∀ y, (o y).length < 2 ^ 31) {fg : WForgery S}
    (s : ShortOut fg) : ∀ m ∈ omuOut o fg, Cost.Short m.2 := by
  simp only [omuOut, List.cons_append, List.mem_cons, List.mem_append, List.mem_map]
  rintro _ (rfl | ⟨io, hio, rfl⟩ | rfl | ⟨⟨⟩⟩)
  · exact ⟨by simp, by simpa using s.1⟩
  · exact ⟨by simp, by simpa using ⟨s.2 io hio, ho _⟩⟩
  · exact ⟨by simp, by simp⟩

variable {k₀ k₁ M mat} (ok : ConfOk (kc := kc) cf) (hP : PubFine c kc wf cf k₀ k₁ M mat) (hq : qE < 2 ^ 64)
include F hE ok hP hq

theorem rest_dead (H : Fun2) : (rest cx cf dec enc A (some (.Dead, []))).outF Gx H = PMF.pure (some false) := by
  have one : (0 : ℕ) + (Env.fuel - 1) + 1 = Env.fuel := by decide
  have gd : ∀ m : Msg, Cost.Short m.2 → ((tableEnv (omuProgram cf cx) dec enc).go (omuProgram cf cx) Env.fuel
      .Dead false m []).run (semF Gx) H = PMF.pure (some (.Dead, []), H) := fun m hm => by
    rw [← one]; exact go_dead F ok hP H _ hm
  have fd : ∀ ms : List Msg, (∀ m ∈ ms, Cost.Short m.2) → ((tableEnv (omuProgram cf cx) dec enc).feed
      (omuProgram cf cx) ms .Dead).run (semF Gx) H = PMF.pure (some (ms.map fun _ => []), H) := by
    intro ms hms
    induction ms with
    | nil => rfl
    | cons m ms ih =>
      rw [Env.feed, run_andThen, gd m (hms m (by simp)), PMF.pure_bind, Option.elim, run_map,
        ih fun x hx => hms x (by simp [hx]), PMF.pure_map]; rfl
  rw [rest_eq hW, _root_.map_bind, Upper.outF]
  refine (sim_det (h' := (tableEnv (omuProgram cf cx) dec enc).serve (omuProgram cf cx)
      (omuCodec (S := C.full c kc) encD)) (g' := semF Gx) (x' := H) (k' := fun _ => .pure (some false))
    (fun m s t => s = some .Dead ∧ t = some .Dead ∧ m < 2 ^ 64) ?_ ?_ (settled_bound hW hE _)
    ⟨rfl, rfl, hq⟩).trans (by simp [PMF.map_bind, PMF.pure_map])
  · rintro q m _ _ ⟨rfl, rfl, hm⟩
    suffices ∃ r, ((tableEnv (omuProgram cf cx) dec enc).serve (omuProgram cf cx)
        (omuCodec (S := C.full c kc) encD) q (some .Dead)).run (semF Gx) H = PMF.pure ((r, some .Dead), H) from
      this.imp fun r e => ⟨_, _, e, e, rfl, rfl, by omega⟩
    have an : ∀ q, Cost.Short ((omuCodec (S := C.full c kc) encD).enc q).2 →
        ∃ r, ((tableEnv (omuProgram cf cx) dec enc).answer (omuProgram cf cx) (omuCodec (S := C.full c kc) encD)
          q (some .Dead)).run (semF Gx) H = PMF.pure ((r, some .Dead), H) := fun q hs =>
      ⟨_, by rw [Env.answer, run_map, gd _ hs, PMF.pure_map]; rfl⟩
    rcases q with (n | b) | ⟨i, r⟩ | ⟨i, x, y⟩
    · exact ⟨(), (run_map ..).trans ((congrArg _ (runF_tick ..)).trans (PMF.pure_map ..))⟩
    all_goals simp only [wServe] at hm; split at hm <;> try omega
    · exact an (.inl b) ⟨by simp [omuCodec], by simpa [omuCodec]⟩
    · exact an (.inr (.eval i r)) ⟨by simp [omuCodec], by simpa [omuCodec]⟩
    · exact an (.inr (.check i x y)) ⟨by simp [omuCodec], by
        rename_i h; simpa [omuCodec] using ⟨h.1, h.2, by erw [length_encD]; omega⟩⟩
  · rintro a m _ _ ha ⟨rfl, -, -⟩
    dsimp only
    rw [Option.elim, run_map]
    erw [fd _ (short_out (S := C.full c kc) (o := encD) (fun y => by erw [length_encD]; omega) ha)]
    rw [PMF.pure_map, PMF.pure_map]
    unfold omuOut
    rw [List.map_append, List.map_singleton, Option.map_some, List.getLastD_concat]
    exact (PMF.pure_map ..).symm

omit ok hP in
theorem rest_ready {G k} (hF : F.Fine cf k k₀ k₁) (hG : Symbols cf k₀ dec enc Gx G) {nZ zS} (sv H)
    (hs : F.Sv k k₀ k₁ sv (fun _ => 0, fun _ _ => none, [])) (hc : sv.count.ok = false) :
    (rest cx cf dec enc A (some (.Ready sv, [(wc C c kc).pk (k.pk, k.π)]))).outF Gx H =
      Upper.outF (shifted G k₁) (some <$> Cost.serve (wc C c kc) (bridge h (proofBytes h f))
        (C.parts c kc nZ zS) (settled A) k) H := by
  exact serve_eq hF hG H (fun b => ⟨qE, hq, tame_bound hW hE b⟩) (fun _ => rfl) hs hc

omit hP hW hE hq in
/-- **The first half**, for a continuation `K` that rejects after `Dead` and plays `D` after `Ready`. -/
theorem out_front {x n g N hh b} (hK : KeyOk wf cf x n g) (hT : TryOk cx N hh b)
    (q1 : asked (Leak.Of.sylvanite_reduce.omu.key_words.tr cf cx) = [])
    (q2 : ∀ xv w : Slice U64, xv.val = u64s x → w.length = n →
      asked (Leak.Of.sylvanite_reduce.omu.key.tr cf cx xv w) = [])
    (G : List Word → P.F → P.F) (hP : ∀ k₀ k₁ M mat, PubFine c kc wf cf k₀ k₁ M mat)
    {K : Option ((omuProgram cf cx).σ × List Bytes) → Upper X RX (Option Bool)}
    {D : (C.full c kc).Pub → U (C.full c kc) Bool}
    (hD : ∀ H, (K (some (.Dead, []))).outF Gx H = PMF.pure (some false))
    (hR : ∀ ws (k : (C.full c kc).Pub) sv H, F.Sv k (g ws).1 (g ws).2.1 sv (fun _ => 0, fun _ _ => none, []) →
      sv.count.ok = false → (K (some (.Ready sv, [(wc C c kc).pk (k.pk, k.π)]))).outF Gx H =
        Upper.outF (shifted (G ws) (g ws).2.1) (some <$> D k) H)
    (hq : ∀ M mat, Upper.Plain (afterK (bridge h (proofBytes h f)) (partsOf C c kc cf) D M mat))
    (hp : ∀ st k₀ k₁ M mat, Reduce.StartRep wf st k₀ k₁ M mat → ∀ n ≥ 2 ^ 24,
      Upper.Plain ((tableEnv (omuProgram cf cx) dec enc).go (omuProgram cf cx) n (.Undone st) false
        (0#u8, []) [] >>= K))
    (hd : Upper.Plain (K (some (.Dead, [])))) :
    Upper.out Gx ((tableEnv (omuProgram cf cx) dec enc).go (omuProgram cf cx) Env.fuel .Fresh false (0#u8, []) x >>= K) {} =
      (Sampler.words n).dist.bind fun ws =>
      (Upper.out (shifted (G ws) (g ws).2.1) (tries (partsOf C c kc cf) (attempt cx) (afterK (bridge h (proofBytes h f))
        (partsOf C c kc cf) D (g ws).2.2.1 (g ws).2.2.2) (C.full c kc).P.keyTries) {}).map some := by
  obtain ⟨e1, e2⟩ := vecOf_spec hK.short.1
  obtain ⟨i, ei, hi⟩ := WP.spec_imp_exists hK.words
  have fu : Env.fuel = (Env.fuel - 2 + 1) + 1 := by decide
  rw [Upper.out_bind, fu, runG_go (P := omuProgram cf cx) (s := omu.Phase.Fresh) (m := (0#u8, [])) Gx
    (r := (omu.Phase.Given (vecOf x), act.Act.Draw i false)) toMsg_nil e1
    (by simp [Program.code, code, Run.of, Leak.Of.sylvanite_reduce.omu.step.tr, ei, asked_seq, q1])
    (by simp [omu.step, ei])]
  simp only [Env.next, Comp.run_bind, Cost.words_eq, run_draw, PMF.bind_map, PMF.bind_bind, Function.comp_def, hi]
  refine bind_congr_support _ fun ws hws => ?_
  have l := length_words hws
  obtain ⟨e3, e4⟩ := vecOf_spec (ws := ws) (l ▸ hK.short.2)
  have l' : (vecOf ws).deref.length = n := by simp [Slice.length, e4, l]
  obtain ⟨st, es, hs⟩ := WP.spec_imp_exists (hK.key (vecOf x).deref (vecOf ws).deref (by simp [e2]) l')
  simp only [Trie.dval, e4, wordsV_u64s] at hs
  rw [runG_go (P := omuProgram cf cx) (s := omu.Phase.Given (vecOf x)) (m := (0#u8, [])) Gx
    (r := (omu.Phase.Marked st params.MAX_KEYGEN_ATTEMPTS, act.Act.Mark)) toMsg_nil e3
    (by simp [Program.code, code, Run.of, Leak.Of.sylvanite_reduce.omu.step.tr, es, asked_seq,
      q2 (vecOf x).deref _ (by simp [e2]) l'])
    (by simp [omu.step, es]), ← Upper.out_bind]
  rw [show (C.full c kc).P.keyTries = 255 + 1 from wf.num.tries.2]
  refine out_tries cf hT Gx _ _ (Reduce.is_public_spec _ _) (n₀ := 2 ^ 24) (fun n hn t => ?_) (fun t => ?_) 255 _
    (by simp [params.MAX_KEYGEN_ATTEMPTS]) _ (by decide) _
  · rw [Upper.out_congr' Gx _ (hp st _ _ _ _ hs n hn) ((hq _ _).map some)
      fun H => go_undone F ok (hP _ _ _ _) hD (hR ws) hs H hn]
    simp [Upper.out, PMF.map_comp, Function.comp_def]
  · rw [Upper.out_congr Gx hd (U' := .pure (some false)) (.pure _ _)
      fun H => (hD H).trans (PMF.pure_map Prod.fst (some false, H)).symm]
    exact PMF.pure_map ..

omit hP in
/-- **The law before compilation.** `G ws` are the symbols of the key that the words `ws` give. -/
theorem out_upper {x n g N hh b} (hK : KeyOk wf cf x n g) (hT : TryOk cx N hh b)
    (q1 : asked (Leak.Of.sylvanite_reduce.omu.key_words.tr cf cx) = [])
    (q2 : ∀ xv w : Slice U64, xv.val = u64s x → w.length = n →
      asked (Leak.Of.sylvanite_reduce.omu.key.tr cf cx xv w) = [])
    (G : List Word → P.F → P.F) (hG : ∀ ws, Symbols cf (g ws).1 dec enc Gx (G ws))
    (hP : ∀ k₀ k₁ M mat, PubFine c kc wf cf k₀ k₁ M mat) (hF : ∀ k k₀ k₁, F.Fine cf k k₀ k₁)
    (hp : ∀ st k₀ k₁ M mat, Reduce.StartRep wf st k₀ k₁ M mat → ∀ n ≥ 2 ^ 24,
      Upper.Plain ((tableEnv (omuProgram cf cx) dec enc).go (omuProgram cf cx) n (.Undone st) false
        (0#u8, []) [] >>= rest cx cf dec enc A))
    (hd : Upper.Plain (rest cx cf dec enc A (some (.Dead, [])))) :
    (upper cx cf dec enc A x).out Gx {} = (Sampler.words n).dist.bind fun ws =>
      ((play (wc C c kc) (bridge h (proofBytes h f)) (partsOf C c kc cf) (attempt cx) (settled A)
        (g ws).2.2.1 (g ws).2.2.2).out (shifted (G ws) (g ws).2.1) {}).map some := by
  have a := fun M mat => after_eq (bridge h (proofBytes h f)) (partsOf C c kc cf) (wc C c kc) (settled A) M mat
  refine (out_front F Gx ok hK hT q1 q2 G hP (K := rest cx cf dec enc A)
    (D := Cost.serve (wc C c kc) (bridge h (proofBytes h f)) (partsOf C c kc cf) (settled A)) (rest_dead F Gx hW hE ok (hP 0 0 0 (g []).2.2.2) hq)
    (fun ws k sv H => rest_ready F Gx hW hE hq (hF _ _ _) (hG ws) sv H)
    (fun M mat => a M mat ▸ (public_after _ _ _ _ _ _).plain) hp hd).trans ?_
  congr 1; funext ws; erw [Cost.play_eq]

end Impl
end Sylvanite
