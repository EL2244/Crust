import Sylvanite.Proof.Math.Uc.QDefs
import Sylvanite.Proof.Math.Final.ClientKey
import Sylvanite.Proof.Math.Final.ClientTyped
import Sylvanite.Spec.Lemmas.Eqns.Spec.Uc.QWrap
/-! The calls of the POPRF adversary built from an environment. -/
namespace Sylvanite.Final.Uc.Wrap
open Model
open Sylvanite.Comp hiding pure
variable {Q O Leak G : Type} {R : Q → Type} {RG : G → Type} [Fintype O] [Nonempty O]
  {S : Scheme Q R Leak} {C : S.ClientSim} {K : Kit S O} {M : Model Q R} {α : Type}
  {cKey cLoad cBlind cEval cFin cVal a k u e v c : ℕ}

/-- a for each hash query and w for each call. -/
abbrev mix (M : Model Q R) (a : ℕ) (w : G → ℕ) : (M.E ⊕ Q) ⊕ G → ℕ :=
  Sum.elim (fun q => a * Sum.elim M.cost (fun _ => 1) q) w

theorem mix_hon {w : G → ℕ} {p : Comp Q R α} {n} (h : p.QBound n) :
    (alone (hon p) : M.Adv G RG α).Cost (mix M a w) (a * n) :=
  (Cost.add ((Hashes.hon (M := M) (G := G) (RG := RG) h).smul a) (Calls.alone (hon p) w)).mono_weight
    (by rintro (q | q) <;> simp)

theorem mix_call {w : G → ℕ} (q : G) {n} (h : w q ≤ n) : (call q : M.Adv G RG _).Cost (mix M a w) n :=
  (Cost.ask ..).mono h

theorem mix_wrap {G' σ : Type} {RG' : G' → Type} {w : G → ℕ} {w' : G' → ℕ}
    {g : ∀ q, σ → M.Adv G' RG' (RG q × σ)} (hg : ∀ q s, (g q s).Cost (mix M a w') (w q))
    {A : M.Adv G RG α} {n} (h : A.Cost (mix M a w) n) (s : σ) : (wrap g A s).Cost (mix M a w') n := by
  rw [wrap_eq]
  refine Cost.sim ?_ h s
  rintro (q | q) s
  exacts [Cost.map (Cost.ask ..) _, hg q s]

theorem cost_map {X β γ : Type} {RX : X → Type} {w : X → ℕ} {f : β → Comp X RX γ} {n}
    (h : ∀ b, (f b).Cost w n) (l : List β) : (l.mapM f).Cost w (l.length * n) := by
  induction l with
  | nil => exact .pure ..
  | cons b l ih =>
    rw [List.mapM_cons]
    exact ((h b).bind fun _ => ih.bind (m := 0) fun _ => .pure ..).mono (by simp [add_mul, add_comm])

theorem mix_low {w : Low → ℕ} (q : Low) {n} (h : w q ≤ n) :
    (low q : M.Adv Low (Low.Ans Leak) _).Cost (mix M a w) n := mix_call q h

theorem cost_take {X β γ : Type} {RX : X → Type} {w : X → ℕ} {f : β → Comp X RX γ} {n}
    (h : ∀ b, (f b).Cost w n) (l : List β) (m : ℕ) : ((l.take m).mapM f).Cost w (m * n) :=
  (cost_map h _).mono (Nat.mul_le_mul_right _ (List.length_take_le ..))

def mixLow (k u e c : ℕ) : Low → ℕ
  | .key _ => k | .upkeep _ => u | .accept .. => e | .test .. => c | _ => 0

def mixCore (n cLoad cBlind cEval cFin a k u e c : ℕ) : SimQ → ℕ
  | .key _ => k | .upkeep _ => u | .accept .. => a * cEval + e | .respond .. => a * cFin + n * c
  | .load _ => a * cLoad | .start .. => a * cBlind | .finish .. => a * cFin + n * c | _ => 0

theorem tests_cost (s : Own S.St) (ys) :
    (tests (M := M) s ys).Cost (mix M a (mixLow k u e c)) (S.nOut * c) :=
  Cost.map (cost_take (n := c) (fun xy : Bytes × Bytes => mix_low (.test (s.i, s.tag, xy.1) xy.2) le_rfl) _ _) _

theorem core_cost (hC : S.Costs C cKey cLoad cBlind cEval cFin cVal)
    (hA : ∀ pk t r x, (K.again pk t r x).QBound cEval) (q s) :
    (core (M := M) K q s).Cost (mix M a (mixLow k u e c))
      (mixCore S.nOut cLoad cBlind cEval cFin a k u e c q) := by
  cases q <;> simp only [core, mixCore]
  · exact (mix_call _ le_rfl).map _
  · exact (mix_call _ le_rfl).map _
  · exact (mix_call _ le_rfl).map _
  · split
    · exact ((mix_hon (hA ..)).map _).mono (Nat.le_add_right ..)
    · exact (mix_call _ (Nat.le_add_left ..)).map _
  · split
    · exact .pure ..
    · refine (Cost.bind (n := 0) (mix_low _ le_rfl) fun _ => ?_).mono (Nat.zero_add _).le
      split
      · refine (mix_hon (hC.finalize ..)).bind fun o => Cost.bind (m := 0) ?_ fun _ => .pure ..
        rcases o with ⟨⟨_, _ | _⟩, _⟩
        exacts [.pure .., tests_cost ..]
      · exact .pure ..
  · exact .pure ..
  · exact .pure ..
  · exact (mix_hon ((S.qbound_clients hC.client ⊤ _ _).mono (by simp [Cli.wLoad, Cli.wStart, Cli.wFinish]))).map _
  · split
    · exact .pure ..
    split
    · exact .pure ..
    split
    · exact (mix_hon (hC.blind ..)).map _
    · refine (Cost.bind (n := 0) (Cost.coin ..) fun xs => ?_).mono (Nat.zero_add _).le
      refine (Cost.bind (n := xs.length * 0) (cost_map (fun x => mix_low (.hide (_, _, x)) le_rfl) _) fun _ => ?_).mono
        (by rw [mul_zero]; exact (Nat.zero_add _).le)
      exact (mix_hon (hC.blind ..)).bind (m := 0) fun _ => .pure ..
  · split
    · exact .pure ..
    refine (mix_hon (hC.finalize ..)).bind fun o => ?_
    rcases o with ⟨⟨_, _ | _⟩, _⟩
    · exact .pure ..
    · dsimp only
      split
      · exact .pure ..
      · exact (tests_cost ..).bind (m := 0) fun _ => .pure ..

/-- Weights of the servers' calls that the wrapper makes. -/
structure Weighs (w : Srv → ℕ) (k u e v c : ℕ) : Prop where
  key : ∀ s, w (.key s) ≤ k
  corrupt : ∀ i, w (.corrupt i) ≤ 0
  upkeep : ∀ i, w (.upkeep i) ≤ u
  eval : ∀ i t r, w (.eval i t r) ≤ e
  value : ∀ i t x, w (.value i t x) ≤ v
  check : ∀ i t x y, w (.check i t x y) ≤ c

def mixOuter {free : Q → Prop} (n cLoad cBlind cEval cFin a k u e v c : ℕ) : Call free → ℕ
  | .key _ => k | .upkeep _ => u | .eval .. => a * cEval + e + (a * cFin + n * c)
  | .value .. => v | .check .. => c
  | .cli (.load _) => a * cLoad | .cli (.start ..) => a * cBlind
  | .cli (.finish ..) => a * cFin + n * c + n * v | _ => 0

theorem outer_cost (hC : S.Costs C cKey cLoad cBlind cEval cFin cVal)
    (hA : ∀ pk t r x, (K.again pk t r x).QBound cEval) {w} (hw : Weighs w k u e v c) (lim q s) :
    (outer (M := M) K lim q s).Cost (mix M a w)
      (mixOuter S.nOut cLoad cBlind cEval cFin a k u e v c q) := by
  have run : ∀ q (s : Outer S), (s.run (M := M) K q).Cost (mix M a w)
      (mixCore S.nOut cLoad cBlind cEval cFin a k u e c q) := fun q s =>
    (mix_wrap (fun q s => by
      cases q <;> simp only [lowReal, mixLow]
      exacts [(mix_call _ (hw.key _)).map _, (mix_call _ (hw.corrupt _)).map _,
        (mix_call _ (hw.upkeep _)).map _, (mix_call _ (hw.eval ..)).map _, .pure ..,
        (mix_call _ (hw.check ..)).map _, .pure ..]) (core_cost hC hA q _) _).map _
  rcases q with ⟨_, h⟩ | _ | _ | _ | _ | _ | _ | (_ | _ | _) <;> simp only [outer, mixOuter]
  · exact h.elim
  · exact (run ..).map _
  · split
    exacts [.pure .., run ..]
  · split
    exacts [.pure .., run ..]
  · split
    · exact .pure ..
    refine (run ..).bind fun _ => ?_
    split
    exacts [.pure .., (run ..).map _]
  · split
    exacts [.pure .., (mix_call _ (hw.value ..)).map _]
  · split
    exacts [.pure .., (mix_call _ (hw.check ..)).map _]
  · exact (run ..).map _
  · split
    exacts [.pure .., (run ..).map _]
  · split
    · exact .pure ..
    split
    · exact .pure ..
    refine (run ..).bind fun _ => ?_
    split
    · exact (cost_take (fun _ => (mix_call _ (hw.value ..)).map _) _ _).bind (m := 0) fun _ => .pure ..
    · exact .pure ..

variable {L : S.Last} {reply : C.St → Comp Q R Bytes} {setLens : List ℕ → C.St → C.St}
  (h : Setting C L K reply setLens M cKey cLoad cBlind cEval cFin cVal) {lim : ℕ∞}
  {Z : Env M (fun _ => False) Leak α} {qH qK qU qE qV qL qS qF : ℕ}

include h
theorem wrapper_cost {w} (hw : Weighs w k u e v c) (hZ : Bound Z qH qK qU qE qV qL qS qF) :
    (wrapper K lim Z).Cost (mix M a w) (a * qH + (k * qK + u * qU +
      (a * cEval + e + (a * cFin + S.nOut * c)) * qE + max v c * qV + a * cLoad * qL + a * cBlind * qS +
      (a * cFin + S.nOut * c + S.nOut * v) * qF)) := by
  refine (mix_wrap (outer_cost h.costs h.again hw lim) (Cost.mono_weight ?_
    ((hZ.hash.smul a).add (((((((hZ.key.smul _).add (hZ.upkeep.smul _)).add (hZ.eval.smul _)).add
      (hZ.value.smul _)).add (hZ.load.smul _)).add (hZ.start.smul _)).add (hZ.finish.smul _)))) _).map _
  rintro (q | ⟨_, h⟩ | _ | _ | _ | _ | _ | _ | (_ | _ | _)) <;>
    simp [mixOuter, Cli.wLoad, Cli.wStart, Cli.wFinish]

theorem wrapper_bound (hZ : Bound Z qH qK qU qE qV qL qS qF) :
    SrvBound (wrapper K lim Z) (tWrap cLoad cBlind cEval cFin qH qE qL qS qF) qK qU qE
      (qV + qF * S.nOut) (qV + (qE + qF) * S.nOut) := by
  have c : ∀ {w k u e v c n}, Weighs w k u e v c → k * qK + u * qU + (e + S.nOut * c) * qE +
      max v c * qV + (S.nOut * c + S.nOut * v) * qF ≤ n → Calls (wrapper K lim Z) w n :=
    fun hw hn => ((wrapper_cost (a := 0) h hw hZ).mono_weight (by rintro (q | q) <;> simp)).mono
      (by simpa using hn)
  refine ⟨((wrapper_cost (a := 1) (w := fun _ => 0) (k := 0) (u := 0) (e := 0) (v := 0) (c := 0) h
      (by constructor <;> simp) hZ).mono_weight (by rintro (q | q) <;> simp)).mono
      (le_of_eq (by simp [tWrap]; ring)),
    c (k := 1) (u := 0) (e := 0) (v := 0) (c := 0) (by constructor <;> simp [Srv.wKey]) (by simp),
    c (k := 0) (u := 1) (e := 0) (v := 0) (c := 0) (by constructor <;> simp [Srv.wUpkeep]) (by simp),
    c (k := 0) (u := 0) (e := 1) (v := 0) (c := 0) (by constructor <;> simp [Srv.wEval]) (by simp),
    c (k := 0) (u := 0) (e := 0) (v := 1) (c := 0) (by constructor <;> simp [Srv.wValue])
      (by simp [mul_comm]),
    c (k := 0) (u := 0) (e := 0) (v := 0) (c := 1) (by constructor <;> simp [Srv.wCheck])
      (le_of_eq (by simp; ring)),
    c (k := 0) (u := 0) (e := 0) (v := 0) (c := 0)
      (by constructor <;> simp [Srv.wSession, Srv.wFinish]) (by simp)⟩

end Sylvanite.Final.Uc.Wrap
