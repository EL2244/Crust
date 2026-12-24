import Sylvanite.Spec.Math.Quantum.ExpCost
import Sylvanite.Spec.QuantumExp
import Sylvanite.Proof.Math.Quantum.MultiLaw
import Sylvanite.Proof.Math.Quantum.SeekCostInst
/-! What the two searches on strings cost. -/
set_option linter.unusedSectionVars false
namespace Sylvanite
open Quantum Suite Seeding Bridge Function
open Sylvanite.Comp hiding pure

namespace Comp.Amort
variable {Q Y α β : Type} {R : Q → Type} {RY : Y → Type} {w : Q → ℕ} {φ : β → ℕ}

theorem mono {c : Comp Q R β} {n m} (h : Amort w φ c n) (e : n ≤ m) : Amort w φ c m := by
  induction h generalizing m with
  | pure a n h => exact .pure _ _ (h.trans e)
  | query q k n _ h l => exact .query _ _ _ _ h (l.trans e)
  | sample p k n _ ih => exact .sample _ _ _ fun b => ih b e

theorem bind {c : Comp Q R α} {f : α → Comp Q R β} {p : α → Prop} {n m l} (h : c.Cost w n)
    (hp : c.Ends p) (hf : ∀ a, p a → Amort w φ (f a) m) (e : n + m ≤ l) : Amort w φ (c >>= f) l := by
  induction h generalizing l with
  | pure a n => cases hp with | pure _ ha => exact (hf a ha).mono (by omega)
  | query q k n _ ih => cases hp with
    | query _ _ hk => exact .query _ _ (n + m) _ (fun r => ih r (hk r) le_rfl) (by omega)
  | sample q k n _ ih => cases hp with | sample _ _ hk => exact .sample _ _ _ fun b => ih b (hk b) e

theorem smul {c : Comp Q R β} {n} (h : Amort w φ c n) (a : ℕ) :
    Amort (fun q => a * w q) (fun b => a * φ b) c (a * n) := by
  induction h with
  | pure _ n h => exact .pure _ _ (Nat.mul_le_mul_left _ h)
  | query q k n m _ e ih => exact .query _ _ _ _ ih (by rw [← mul_add]; exact Nat.mul_le_mul_left _ e)
  | sample p k n _ ih => exact .sample _ _ _ ih

theorem cost {c : Comp Q R β} {n m} (h : Amort w φ c n) {v : Y → ℕ} {g : ∀ q, Comp Y RY (R q)}
    (hg : ∀ q, (g q).Cost v (w q)) {f : β → Comp Y RY α} (hf : ∀ a, (f a).Cost v (φ a + m)) :
    (c.subst g >>= f).Cost v (n + m) := by
  induction h with
  | pure a n h => exact (hf a).mono (by omega)
  | query q k n l _ e ih => rw [subst_query, bind_assoc]; exact (hg q).bind' ih (by omega)
  | sample p k n _ ih => exact .sample _ _ _ ih
end Comp.Amort

theorem Comp.map_bind' {Q α β γ : Type} {R : Q → Type} (f : α → β) (c : Comp Q R α)
    (k : β → Comp Q R γ) : (f <$> c).bind k = c >>= fun a => k (f a) := bind_map_left f c k

theorem Comp.Ends.any {Q α : Type} {R : Q → Type} (c : Comp Q R α) : c.Ends fun _ => True := by
  induction c with
  | pure => exact .pure _ trivial
  | query _ _ ih => exact .query _ _ ih
  | sample _ _ ih => exact .sample _ _ ih

namespace Suite.QPrf
variable {S : Suite} {u : ℕ}

/-- The calls of the server that read or write a table. -/
def wTable : IQ S u → ℕ
  | .sym .. | .reveal .. | .hide .. => 0
  | _ => 1

theorem table_chunks (s : St S u) (x) : (chunks s x).Cost wTable 0 := by
  unfold chunks
  split
  · refine ((cost_forFin (m := 0) fun j => ?_).mono (by simp)).map _
    unfold symM
    split
    exacts [.pure _ _, (Cost.ask _).map _]
  · exact .pure _ _

theorem table_reveals (g h μ γ js) (s : St S u) : (reveals g h μ γ js s).Cost wTable 0 ∧
    (reveals g h μ γ js s).Ends fun s' => s'.hid = s.hid := by
  induction js generalizing s with
  | nil => exact ⟨.pure _ _, .pure _ rfl⟩
  | cons j js ih =>
    rw [reveals]
    split
    · exact ih s
    refine ⟨(Cost.ask _).bind (m := 0) fun v => ?_, Ends.bind' _ fun v => ?_⟩ <;> dsimp only <;> split
    exacts [(Cost.ask _).bind (m := 0) fun _ => (ih _).1, (ih _).1,
      Ends.bind' _ fun _ => (ih _).2.mono fun _ e => e, (ih _).2.mono fun _ e => e]

theorem amort_settle {β φ} (s : St S u) {f : St S u → IM S u β} {m}
    (hf : ∀ s', Amort wTable φ (f s') (s'.hid.length + m)) :
    Amort wTable φ (settle s >>= f) (s.hid.length + m) := by
  classical
  rw [settle, bind_assoc]
  refine .bind (n := (s.hid.filter fun x => ¬ s.Pending x).length) ?_ (.any _) (fun _ _ => hf _) ?_
  · generalize List.filter _ s.hid = xs
    induction xs with
    | nil => exact .pure _ _
    | cons x xs ih =>
      rw [List.forM_eq_forM, List.forM_cons, ← List.forM_eq_forM]
      exact Cost.bind' (n := 1) ((table_chunks s x).bind (m := 1) fun _ => Cost.ask _) (fun _ => ih)
        (by simp; omega)
  · have := List.length_eq_length_filter_add (l := s.hid) fun x => decide (s.Pending x)
    simp only [decide_not] at this ⊢
    omega

theorem amort_server (K : Keys S u) (q : PQ S u) (s) :
    Amort wTable (fun o => o.2.hid.length) (server K q s)
      (s.hid.length + match q with | .eval .. => 2 | .value .. => 2 | _ => 0) := by
  rcases q with ⟨i, t, ct, v⟩ | ⟨i, t, x⟩ | i
  · refine .bind (m := s.hid.length + 1) (Cost.ask _) (.any _) (fun _ _ => ?_) (by simp [wTable]; omega)
    dsimp only
    split
    swap; · exact .pure _ _ (by simp)
    split
    · exact .pure _ _ (by simp)
    split
    · exact .pure _ _ (by simp)
    refine .bind (table_reveals ..).1 (table_reveals ..).2 (fun s₁ e => ?_) (zero_add _).le
    refine e ▸ amort_settle _ fun s₂ => ?_
    split
    · exact .pure _ _ (by simp)
    split
    · exact .query _ _ (s₂.hid.length + 1) _ (fun _ => .pure _ _ (by simp)) (by simp [wTable])
    · exact .bind (table_chunks ..) (.any _) (fun _ _ => .query _ _ s₂.hid.length _
        (fun _ => .pure _ _ le_rfl) (by simp [wTable]; omega)) (zero_add _).le
  · refine .bind (m := s.hid.length + 1) (Cost.ask _) (.any _) (fun _ _ => ?_) (by simp [wTable]; omega)
    split
    · exact .query _ _ s.hid.length _ (fun _ => .pure _ _ le_rfl) (by simp [wTable]; omega)
    · exact .pure _ _ (by simp)
  · exact amort_settle (m := 0) _ fun _ => .pure _ _ le_rfl
end Suite.QPrf

namespace Final.QPrf
open Suite.QPrf Model
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N}
  {E : (C.suite N).cl.Thin} {u : ℕ} {M : Reg Bytes} {α : Type} {d : (C.suite N).ServerKey}
  {K : Keys (C.suite N) u} {i : Fin u}

/-- Weights of the adversary's own calls, of the server's tables and of the symbols of key `i`. -/
noncomputable def wWire (o : Op (RB Bytes Block) M ⊕ TQ C N → ℕ) (c a s : ℕ) (i : Fin u) : WF C N u M → ℕ
  | .inl (_, .inl x) => o x
  | .inl (_, .inr _) => c
  | .inr y => a * wTable y + s * Suite.QPrf.wOwn i y

def wCalls (o : Op (RB Bytes Block) M ⊕ TQ C N → ℕ) (c e v : ℕ) : FQ C N u M → ℕ
  | .inl x => o x
  | .inr (.inl _) => c
  | .inr (.inr (.eval ..)) => e
  | .inr (.inr (.value ..)) => v
  | .inr (.inr (.corrupt _)) => 0

theorem table_wire {o c a} {B : FProg C N u M α} {n} (h : B.Cost (wCalls o c (a * 2) (a * 2)) n) (s) :
    (B.simE (wireF K i) s).Cost (wWire o c a 0 i) (a * s.hid.length + n) := by
  induction h generalizing s with
  | pure => exact .pure _ _
  | sample p k n _ ih => exact .sample _ _ _ fun b => ih b s
  | query x k n _ ih =>
    rcases x with x | v | y
    iterate 2 exact Cost.query' (fun r => ih r s) (by simp [wWire, wCalls]; omega)
    erw [Comp.simE]
    simp only [wireF]
    split_ifs
    · exact .pure _ _
    have am := (amort_server K y s).smul a
    refine Eq.mpr (congrArg (Cost _ · _) (map_bind' ..)) ?_
    refine (am.cost (v := wWire o c a 0 i) (m := n) (fun y => ?_) fun o => ?_).mono ?_
    · exact (Cost.ask _).mono (by simp [wWire])
    · exact ih o.1 o.2
    cases y <;> simp [wCalls, mul_add] <;> omega

theorem sym_wire {B : FProg C N u M α} {n} (h : B.Cost (wCalls (fun _ => 0) 0 P.nMain 0) n) {s}
    (hs : i ∉ s.cor) : (B.simE (wireF K i) s).Cost (wWire (fun _ => 0) 0 0 1 i) n := by
  induction h generalizing s with
  | pure => exact .pure _ _
  | sample p k n _ ih => exact .sample _ _ _ fun b => ih b hs
  | query x k n _ ih =>
    rcases x with x | v | y
    iterate 2 exact Cost.query' (fun r => ih r hs) (by simp [wWire, wCalls])
    erw [Comp.simE]
    simp only [wireF]
    split_ifs with e
    · exact .pure _ _
    refine Eq.mpr (congrArg (Cost _ · _) (map_bind' ..)) ?_
    refine (Cost.bind_ends (w := wWire (fun _ => 0) 0 0 1 i) (m := n) (Cost.subst (fun y => ?_)
      (sym_server K hs y e).1) (ends_subst (sym_server K hs y e).2 _) fun o ho => ?_).mono ?_
    · exact (Cost.ask _).mono (by simp [wWire])
    · exact ih o.1 ho
    cases y <;> exact le_rfl

variable {ρ : ∀ q : (C.seeding N).Q, Comp Bytes (RB Bytes Block) ((C.seeding N).R q)}
  {v : EX T E u M → ℕ} {st : Bytes → ℕ} {sz : (C.seeding N).Q → ℕ} {a b s cv ca : ℕ}

variable (ρ v st sz a b s cv ca) in
/-- Prices: `st` for a string, `a` for another read or a write, `b` for a measurement, `s` for a
symbol; `ρ q` costs `sz q`, a verification `cv` and its auxiliary reads `ca`. -/
structure Prices : Prop where
  str : ∀ x, v (.inr (.inl (.inl x))) = st x
  ent : ∀ x, v (.inr (.inl (.inr x))) = a
  ap : ∀ x, v (.inl (.ap x)) = a
  peek : ∀ x, v (.inl (.peek x)) = a
  meas : ∀ g, v (.inl (.meas g)) = b
  sym : ∀ y, v (.inr (.inr y)) = s
  read : ∀ q, (ρ q).Cost st (sz q)
  verify : ∀ x K π, ((C.suite N).cl.verify x K π).Cost (fun q => max a (sz (.inl (.inr (.inl q))))) cv
  aux : ∀ x K π, (E.aux x π).Cost (fun q => sz (.inl (.inr (.inl q)))) ca ∨
    (C.suite N).cl.verify x K π = pure false

variable (z : Prices ρ v st sz a b s cv ca)
include z

theorem cost_strs {β} {p : Comp Bytes (RB Bytes Block) β} {n} (h : p.Cost st n) :
    (strs T E p).Cost v n := Cost.subst (fun b => (Cost.ask _).mono (z.str b).le) h
theorem cost_entryM (x) : (entryM T E x).Cost v a := (Cost.ask _).mono (z.ent x).le
theorem cost_askC (x) : (askC T E x).Cost v a := (Cost.ask _).mono (z.ap _).le
theorem cost_peekT (x) : (peekT T E x).Cost v a := (Cost.ask _).mono (z.peek _).le
theorem cost_symsM {β} {c : (C.suite N).Sym β} {n} (h : c.QBound n) : (symsM T E c).Cost v (s * n) :=
  Cost.subst (w := fun _ => s * 1) (fun q => (Cost.ask _).mono (by simp [z.sym])) (Cost.smul s h)

theorem cost_givenM (G x h) : (givenM T E K G x h).Cost v (4 * a) := by
  have rd : ∀ o : Option (Ent (C.suite N) u), (o.elim (pure none) fun x =>
      (fun r => some (⟨x, r⟩ : Σ x, EntR _ u x)) <$> entryM T E x).Cost v a := by
    rintro (_ | x); exacts [.pure _ _, (cost_entryM z x).map _]
  cases h
  case hc =>
    simp only [givenM]; cases hcOf K _
    exacts [.pure _ _, ((cost_askC z _).map _).mono (by omega)]
  all_goals
    refine (rd _).bind' (m := 3 * a) (fun _ => (rd _).bind' (m := 2 * a) (fun _ => (rd _).bind' (m := a)
      (fun _ => ?_) (by omega)) (by omega)) (by omega)
    first | exact .pure _ _ | exact ((cost_askC z _).map _).bind' (m := 0) (fun _ => .pure _ _) le_rfl

theorem cost_readE (G x q) : (readE T E K G ρ x q).Cost v (Sum.elim st sz q + 4 * a) := by
  rcases q with b | (q | q | q) | q
  · refine (cost_strs z (Cost.ask b)).bind fun r => ?_
    split
    · exact (cost_givenM z ..).map _
    · cases (carve T.β E).src b
      exacts [.pure _ _, ((cost_peekT z _).map _).mono (by omega)]
  · refine (cost_givenM z ..).bind' (m := sz (.inl (.inl q))) ?_ (add_comm ..).le
    rintro (_ | _); exacts [cost_strs z (z.read _), .pure _ _]
  · refine Cost.map ?_ _
    unfold ProofSys.Thin.tryOwn
    cases E.src q
    exacts [((cost_strs z (z.read _)).map _).mono le_self_add, ((cost_peekT z _).map _).mono (by omega)]
  all_goals exact (cost_strs z (z.read _)).mono le_self_add

theorem cost_tryCheck (x Kf π) : (E.tryCheck (fun q => strs T E (ρ (.inl (.inr (.inl q))))) (peekT T E)
    (measT T E) x Kf π).Cost v (cv + ca + b) := by
  unfold ProofSys.Thin.tryCheck
  rcases z.aux x Kf π with ha | ha
  · refine (Cost.simE (fun q _ => Cost.map ?_ _) (z.verify x Kf π) _).bind' (m := ca + b) ?_ (by omega)
    · unfold ProofSys.Thin.tryRead
      cases E.src q
      exacts [((cost_strs z (z.read _)).map _).mono (le_max_right ..),
        ((cost_peekT z _).map _).mono (le_max_left ..)]
    · rintro (_ | ⟨_ | _, _⟩)
      iterate 2 exact .pure _ _
      exact (Cost.subst (fun q => cost_strs z (z.read _)) ha).bind fun _ =>
        (((Cost.ask _).mono (z.meas _).le).map _).map _
  · rw [ha]; exact .pure _ _

variable {o : Op (RB Bytes Block) M → ℕ} (ho : ∀ I, v (.inl (.act I)) ≤ o (.act I))
  (hq : ∀ q m, v (.inl (.query m)) ≤ o (.query q))

include ho hq in
theorem cost_execF (G ctx x V) : (execF T E K G ρ ctx i x V).Cost v
    (wWire (Sum.elim o fun q => Sum.elim st sz q + 4 * a) (cv + ca + b) a s i x) := by
  rcases x with ⟨_, ((I | q) | q) | x⟩ | y
  · exact ((Cost.ask _).mono (ho I)).map _
  · exact ((Cost.ask _).mono (hq q _)).map _
  · exact (cost_readE z ..).map _
  · exact (cost_tryCheck z ..).map _
  cases y <;> simp only [execF, wWire, wTable, Suite.QPrf.wOwn, mul_one, mul_zero, add_zero, zero_add]
  case sym => split_ifs; exacts [(cost_symsM z (Cost.ask _)).map _, .pure _ _]
  case reveal => exact .pure _ _
  case hc => exact (cost_askC z _).map _
  case hide => exact .sample _ _ _ fun _ => .pure _ _
  case unveil => split; exacts [((Cost.ask _).mono (z.ap _).le).map _, .pure _ _]
  all_goals exact (cost_entryM z _).map _

theorem cost_testE (x c) : (testE T E K i x c).Cost v (2 * a + s * (P.nChk + 1)) := by
  have t : ∀ η, (symsM T E (testHit (QR := QR C N) K η i x c)).Cost v (s * (P.nChk + 1)) := fun η =>
    cost_symsM z (qb_test1 (RR := RR C N) (M := ⟨Unit, ∅, ⟨fun _ => 1, by simp⟩⟩) K i η
      (some (.ask x c)) ())
  rcases c with (_ | _ | _ | _ | _ | _) | _
  case inl.h2 =>
    exact (cost_entryM z _).bind' (fun _ => (cost_entryM z _).bind fun _ => t _) (by omega)
  all_goals exact (t _).mono le_add_self

theorem cost_finalE (two x) : (finalE T E K i two x).Cost v
    (v (.inl (.act (Instr.readOut M.W))) + (2 * a + b + s * (P.nChk + 1))) := by
  have t : ∀ x (c : Option (Q₂ C N)), (c.elim (pure false) (testE T E K i x)).Cost v
      (2 * a + b + s * (P.nChk + 1)) := by
    rintro x (_ | c); exacts [.pure _ _, (cost_testE z ..).mono (by omega)]
  unfold finalE
  split
  · exact (Cost.ask _).bind' (fun _ => t ..) le_rfl
  · exact (t ..).mono le_add_self
  · exact (cost_testE z ..).mono (by omega)
  · split_ifs
    · exact ((Cost.ask _).mono (z.meas _).le).bind' (fun _ => (cost_symsM z (qb_chunksS _)).map _)
        (by show b + s * P.nChk ≤ _; rw [mul_add]; omega)
    · exact .pure _ _
  · exact .pure _ _
end Final.QPrf

namespace Final.QPrf
open Suite.QPrf Model
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N}
  {E : (C.suite N).cl.Thin} {u : ℕ} {M : Reg Bytes} {α : Type} {d : (C.suite N).ServerKey}
  {ρ : ∀ q : (C.seeding N).Q, Comp Bytes (RB Bytes Block) ((C.seeding N).R q)}

/-- The other keys, the adversary's calls, the symbols of `qE` requests and the test. -/
theorem cost_expS {J : Maker C N} {y} (hJ : J.Calls u y) {v : EX T E (u + 1) M → ℕ} {st sz a b s cv ca} (z : Prices ρ v st sz a b s cv ca)
    {o : Op (RB Bytes Block) M → ℕ} (ho : ∀ I, v (.inl (.act I)) ≤ o (.act I))
    (hq : ∀ q m, v (.inl (.query m)) ≤ o (.query q)) {m l qE} (hs : ∀ q, sz q ≤ m) {A : RestS T M α}
    (hA : ∀ k, Cost (Sum.elim (Sum.elim o fun q => Sum.elim st sz q + 4 * a)
      (wSrv (m + 4 * a + (cv + ca + b) + a * 2) (a * 2))) (A k) l)
    (hE : ∀ k, Calls (A k) Srv.wEval qE) (two n) [NeZero n] (k) :
    (expG T E ρ d J A two n k).Cost v (y * m +
      (l + s * (P.nMain * qE) + (v (.inl (.act (Instr.readOut M.W))) + (2 * a + b + s * (P.nChk + 1))))) := by
  refine cost_amongS hJ (fun q => (cost_via₂ (fun q => cost_strs z (z.read q)) q).mono (hs _))
    (fun ks i => .sample _ _ _ fun j => Cost.bind (Cost.sim (cost_execF z ho hq _ _)
      (stopAt_cost _ ?_ _) _) ?_) k
  · refine ((((table_wire (cost_advF (h := m + 4 * a) (fun _ _ => Nat.add_le_add_right (hs _) _)
      (fun _ => le_rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ => rfl) hA _ _) {}).mono
      (by simp)).add ((sym_wire (cost_advF (h := 0) (c := 0) (fun _ _ => le_rfl) (fun _ => le_rfl)
      (fun _ _ _ _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ => rfl) (fun k =>
        (Cost.smul P.nMain (hE k)).mono_weight ?_) _ _) (by simp)).smul s))).mono_weight ?_
    · rintro (_ | q)
      · exact Nat.zero_le _
      · cases q
        case eval => show 0 + 0 + P.nMain ≤ P.nMain * 1; omega
        all_goals exact Nat.zero_le _
    · rintro (⟨_, _ | _⟩ | y)
      iterate 2 exact Nat.le_add_right ..
      simp [wWire]
  · rintro ⟨_ | x, _⟩
    exacts [.pure _ _, cost_finalE z ..]

end Final.QPrf
end Sylvanite
