import Sylvanite.Spec.Code.Pw.Play
import Sylvanite.Proof.Impl.Pw.Stores
import Sylvanite.Proof.Math.Final.TransferRefine
import Sylvanite.Proof.Impl.Pw.Strings
/-!
A code game whose steps do what the steps of a game of Spec/Passwords do has the outcome of that game against the
adversary whose oversized calls are refused.
-/
open Aeneas Aeneas.Std sylvanite_pw PMF

namespace Sylvanite.Impl.Pw
open Sylvanite.Pw Final Final.Model
variable {η K St SK β β' γ γ' ρ : Type} {ans : ∀ q : Call K St SK, η → q.Ans × η}

/-- From every state of the host, the code and the program end in the same state with related results. -/
def Agrees (ans : ∀ q : Call K St SK, η → q.Ans × η) (R : β → β' → Prop) (r : Run η β) (p : Hon K St SK β') : Prop :=
  ∀ h, ∃ a b h', r h = some (a, h') ∧ exec ans p h = some (b, h') ∧ R a b

namespace Agrees
theorem pure {R : β → β' → Prop} {a b} (h : R a b) : Agrees ans R (Pure.pure a) (Pure.pure b) :=
  fun s => ⟨a, b, s, rfl, rfl, h⟩
theorem bind {R : β → β' → Prop} {T : γ → γ' → Prop} {r p} {f : β → Run η γ} {k : β' → Hon K St SK γ'}
    (h : Agrees ans R r p) (hk : ∀ a b, R a b → Agrees ans T (f a) (k b)) : Agrees ans T (r >>= f) (p >>= k) := fun s => by
  obtain ⟨a, b, s', e, e', x⟩ := h s
  obtain ⟨a', b', s'', g, g', y⟩ := hk a b x s'
  refine ⟨a', b', s'', ?_, by rw [exec_bind, e']; exact g', y⟩
  show (r s).bind _ = _
  rw [e]; exact g
theorem mono {R T : β → β' → Prop} {r p} (h : Agrees ans R r p) (hR : ∀ a b, R a b → T a b) : Agrees ans T r p :=
  fun s => let ⟨a, b, s', e, e', x⟩ := h s; ⟨a, b, s', e, e', hR a b x⟩
theorem map {R : β → β' → Prop} {T : γ → γ' → Prop} {r p} {f : β → γ} {k : β' → γ'} (h : Agrees ans R r p)
    (hk : ∀ a b, R a b → T (f a) (k b)) : Agrees ans T (f <$> r) (k <$> p) := by
  rw [← bind_pure_comp f r, Comp.map_def]; exact h.bind fun a b x => .pure (hk a b x)
/-- What is known of the program's result may be added. -/
theorem and {R : β → β' → Prop} {P : β' → Prop} {r p} (h : Agrees ans R r p)
    (hP : ∀ s b s', exec ans p s = some (b, s') → P b) : Agrees ans (fun a b => R a b ∧ P b) r p :=
  fun s => let ⟨a, b, s', e, e', x⟩ := h s; ⟨a, b, s', e, e', x, hP _ _ _ e'⟩
theorem ask (q : OQ K St SK) : Agrees ans Eq (Run.ask ans q) (Comp.ask (R := Call.Ans) (.oprf q)) :=
  fun _ => ⟨_, _, _, rfl, rfl, rfl⟩
theorem rand_ask (q : Call K St SK) : Agrees ans Eq (fun h => some (ans q h)) (Comp.ask (R := Call.Ans) q) :=
  fun _ => ⟨_, _, _, rfl, rfl, rfl⟩
end Agrees

/-- Both fail with the same error, or the results are related. -/
def Both (R : β → β' → Prop) : Except Err β → Except Err β' → Prop
  | .ok a, .ok b => R a b
  | .error e, .error e' => e = e'
  | _, _ => False

/-- `Agrees` for code and parties that may fail. -/
abbrev AgreesE (ans : ∀ q : Call K St SK, η → q.Ans × η) (R : β → β' → Prop) (r : ExceptT Err (Run η) β)
    (p : Party K St SK β') : Prop := Agrees ans (Both R) r.run p.run

namespace AgreesE
theorem pure {R : β → β' → Prop} {a b} (h : R a b) : AgreesE ans R (Pure.pure a) (Pure.pure b) := Agrees.pure h
theorem throw {R : β → β' → Prop} (e) : AgreesE ans R (throw e) (throw e) := Agrees.pure rfl
theorem bind {R : β → β' → Prop} {T : γ → γ' → Prop} {r p} {f : β → ExceptT Err (Run η) γ} {k : β' → Party K St SK γ'}
    (h : AgreesE ans R r p) (hk : ∀ a b, R a b → AgreesE ans T (f a) (k b)) : AgreesE ans T (r >>= f) (p >>= k) := by
  refine Agrees.bind h fun a b x => ?_
  rcases a with _ | a <;> rcases b with _ | b
  · exact Agrees.pure x
  · exact x.elim
  · exact x.elim
  · exact hk a b x
theorem mono {R T : β → β' → Prop} {r p} (h : AgreesE ans R r p) (hR : ∀ a b, R a b → T a b) : AgreesE ans T r p :=
  Agrees.mono h fun a b x => by rcases a with _ | a <;> rcases b with _ | b <;> first | exact x | exact hR _ _ x
end AgreesE

theorem both_of_resV {v : ρ → β} {ok : ρ → Prop} {r : Res ρ} {e} (h : resV v r = some e) (hk : ∀ a, r = .Ok a → ok a) :
    ∃ x, Run.res r = some x ∧ Both (fun a b => b = v a ∧ ok a) x e := by
  rcases r with a | er
  · cases h; exact ⟨_, rfl, rfl, hk a rfl⟩
  · obtain ⟨x, h1, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨.error x, by simp only [Run.res, resV, h1]; rfl, rfl⟩

section
variable {𝒪 : List Byte → Block} [Hashing 𝒪] {I : host.Host η K St SK} {H : HostSpec I}

theorem AgreesE.call {x : η → Result (Res ρ × η)} {p : Party K St SK β} {v ok} (h : ∀ s, H.Does (x s) s p v ok) :
    AgreesE H.ans (fun a b => b = v a ∧ ok a) (.mk (Run.call x)) p := fun s => by
  obtain ⟨⟨r, s'⟩, e, ⟨y, h1, h2⟩, h3⟩ := WP.spec_imp_exists (h s)
  obtain ⟨z, g1, g2⟩ := both_of_resV h1 h3
  exact ⟨z, y, s', by simp only [ExceptT.run, ExceptT.mk, Run.call, e, Code.value_ok, Option.bind_some, g1]; rfl, h2, g2⟩

/-! ### The logging host -/

def logAns (ans : ∀ q : Call K St SK, η → q.Ans × η) (q : Call K St (Key SK)) (h : η × List (Bytes × Bytes × Bytes)) :
    q.Ans × η × List (Bytes × Bytes × Bytes) :=
  match q with
  | .block s => ((ans (.block s) h.1).1, (ans (.block s) h.1).2, h.2)
  | .rand n => ((ans (.rand n) h.1).1, (ans (.rand n) h.1).2, h.2)
  | .hard c a y => ((ans (.hard c a y) h.1).1, (ans (.hard c a y) h.1).2, h.2)
  | .oprf .gen => ((ans (.oprf .gen) h.1).1.map fun k => ((k.2.2, k.1), k.2), (ans (.oprf .gen) h.1).2, h.2)
  | .oprf (.corrupt k) => ((ans (.oprf (.corrupt k.2)) h.1).1, (ans (.oprf (.corrupt k.2)) h.1).2, h.2)
  | .oprf (.evaluate k t r) => let o := ans (.oprf (.evaluate k.2 t r)) h.1
    (o.1, o.2, if Option.isSome o.1 then (k.1, t, r) :: h.2 else h.2)
  | .oprf (.validate pk r) => ((ans (.oprf (.validate pk r)) h.1).1, (ans (.oprf (.validate pk r)) h.1).2, h.2)
  | .oprf (.blind k t x) => ((ans (.oprf (.blind k t x)) h.1).1, (ans (.oprf (.blind k t x)) h.1).2, h.2)
  | .oprf (.finalize st r) => ((ans (.oprf (.finalize st r)) h.1).1, (ans (.oprf (.finalize st r)) h.1).2, h.2)

omit [Hashing 𝒪] in
theorem exec_logged (p : Hon K St (Key SK) β) (l h) :
    exec ans (p.sim logged l) h = (exec (logAns ans) p (h, l)).map fun o => ((o.1, o.2.2), o.2.1) := by
  induction p generalizing l h with
  | pure a => rfl
  | sample => rfl
  | query q k ih =>
    rcases q with _ | _ | _ | (_ | _ | _ | _ | _ | _) <;> exact ih ..

def HostSpec.logging (H : HostSpec I) : HostSpec (logging I) where
  ans := logAns H.ans
  shape := H.shape
  block s h := by simp [logAns, H.block]
  rand h n hn := WP.spec_bind (H.rand h.1 n hn) fun ⟨_, _⟩ ⟨v, e, a, b⟩ =>
    (WP.spec_ok _).2 ⟨v, e, a, by simp [logAns, ← b]⟩
  hard h c s y := WP.spec_bind (H.hard h.1 c s y) fun ⟨_, _⟩ ⟨v, e, a, b⟩ =>
    (WP.spec_ok _).2 ⟨v, e, a, by simp [logAns, ← b]⟩
  shapes h k := H.shapes h.1 k
  blind h k t x := WP.spec_bind (H.blind h.1 k t x) fun ⟨_, _⟩ ⟨a, b⟩ => (WP.spec_ok _).2 ⟨by simp [logAns, ← a], b⟩
  finalize h k t := WP.spec_bind (H.finalize h.1 k t) fun ⟨_, _⟩ ⟨a, b⟩ => (WP.spec_ok _).2 ⟨by simp [logAns, ← a], b⟩
  evaluate h k t x := WP.spec_bind (H.evaluate h.1 k.2 t x) fun ⟨_, _⟩ a => (WP.spec_ok _).2 (by
    simp only [WP.uncurry'_pair] at a ⊢; simp [logAns, ← a])

omit [Hashing 𝒪] in
theorem Agrees.logs {R : β → β' → Prop} {r p} (h : Agrees (logAns ans) R r p) (l) :
    Agrees ans (fun a b => R a.1 b.1 ∧ a.2 = b.2) (r.logs l) (p.sim logged l) := fun s => by
  obtain ⟨a, b, s', e, e', x⟩ := h (s, l)
  exact ⟨(a, s'.2), (b, s'.2), s'.1, by rw [Run.logs, e]; rfl, by rw [exec_logged, e']; rfl, x, rfl⟩
end

/-- References of new keys and responses are short. -/
structure Tame (ans : ∀ q : Call K St SK, η → q.Ans × η) : Prop where
  gen : ∀ h, ∀ k ∈ (ans (.oprf .gen) h).1, k.2.2.length < 2 ^ 20
  evaluate : ∀ k t r h, ∀ x ∈ (ans (.oprf (.evaluate k t r)) h).1, x.length < 2 ^ 20

theorem Tame.logs (h : Tame ans) : Tame (logAns ans) where
  gen s k hk := by obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hk; exact h.gen _ x hx
  evaluate k t r s := h.evaluate k.2 t r s.1

theorem exec_bind_ok {c : Party K St SK β} {f : β → Party K St SK γ} {h y h'}
    (e : exec ans (c >>= f).run h = some (.ok y, h')) :
    ∃ x s, exec ans c.run h = some (.ok x, s) ∧ exec ans (f x).run s = some (.ok y, h') := by
  rw [exec_run_bind] at e
  obtain ⟨⟨_ | x, s⟩, e1, e2⟩ := Option.bind_eq_some_iff.1 e
  · cases e2
  · exact ⟨x, s, e1, e2⟩

theorem Tame.answers (T : Tame ans) (seen tag ws) : ∀ h o h', exec ans (Pw.answers seen tag ws).run h = some (.ok o, h') →
    ∀ e ∈ o.2, e.2.length < 2 ^ 20 := by
  induction ws with
  | nil => rintro h o h' ⟨⟩; simp
  | cons w ws ih =>
    obtain ⟨sk, req, id, len⟩ := w
    have mp : ∀ {f : _ → Option Bytes × List (Bytes × Bytes)} {h o h'},
        exec ans (f <$> Pw.answers seen tag ws).run h = some (.ok o, h') →
        ∃ x, o = f x ∧ ∀ e ∈ x.2, e.2.length < 2 ^ 20 := fun e => by
      rw [exec_run_map] at e
      obtain ⟨⟨_ | x, s⟩, e1, e2⟩ := Option.map_eq_some_iff.1 e <;> cases e2
      exact ⟨x, rfl, ih _ _ _ e1⟩
    intro h o h' e
    unfold Pw.answers at e
    split at e
    · obtain ⟨x, rfl, hx⟩ := mp e; exact hx
    · obtain ⟨r, s, e1, e2⟩ := exec_bind_ok e
      cases e1
      have := T.evaluate sk tag req h
      generalize (ans (.oprf (.evaluate sk tag req)) h).1 = r at this e2
      rcases r with _ | r
      · cases e2; simp
      dsimp only at e2
      split at e2
      · cases e2; simpa using this r rfl
      · obtain ⟨x, rfl, hx⟩ := mp e2
        simpa using ⟨this r rfl, by simpa using hx⟩

/-- New cache entries are short. -/
theorem Tame.fresh (T : Tame ans) {shape keys seen tag asks} {budget : ℕ → Bool → β → Party K St SK β} {b h o h'}
    (e : exec ans (Pw.evaluate shape keys seen tag asks budget b).run h = some (.ok o, h')) :
    ∀ x ∈ o.2.1, x.2.length < 2 ^ 20 := by
  obtain ⟨w, s, -, e⟩ := exec_bind_ok e
  dsimp only at e
  split at e
  on_goal 1 => obtain ⟨_, _, -, e⟩ := exec_bind_ok e
  all_goals
    obtain ⟨x, s, e1, e⟩ := exec_bind_ok e
    split at e <;> obtain ⟨_, _, -, e⟩ := exec_bind_ok e <;> cases e <;> exact T.answers _ _ _ _ _ _ e1

/-! ### Machine values -/
theorem bV_buf {b : Bytes} (h : b.length < 2 ^ 32) : bV (buf b) = b := Coins.bV_buf h
theorem sV_str {b : Bytes} (h : b.length < 2 ^ 32) : sV (str b) = b := by
  rw [str, sV, deref_val]; exact Coins.bV_buf h
theorem length_buf {b : Bytes} (h : b.length < 2 ^ 32) : (buf b).val.length = b.length := Coins.length_buf h
theorem length_str {b : Bytes} (h : b.length < 2 ^ 32) : (str b).val.length = b.length := by
  rw [str, deref_val]; exact Coins.length_buf h
theorem u32_val {n} (h : n < 2 ^ 32) : (u32 n).val = n := Nat.mod_eq_of_lt h
theorem u64_val {n} (h : n < 2 ^ 64) : (u64 n).val = n := Nat.mod_eq_of_lt h
theorem vecOf_val {T} {l : List T} (h : l.length < 2 ^ 32) : (vecOf l).val = l := by
  have : l.length ≤ Usize.max := by have := Usize.cMax_bound; scalar_tac
  simp [vecOf, this]
theorem keysV_named {l : List (Key K)} (h : ∀ k ∈ l, k.1.length < 2 ^ 32) : keysV (l.map named) = l := by
  rw [keysV, List.map_map]
  exact (List.map_congr_left (g := id) fun k hk => show (bV (buf k.1), k.2) = k by rw [bV_buf (h k hk)]).trans (List.map_id l)

/-! ### The tape -/
section
variable {Q : Type} {R : Q → Type} {σ α : Type} {w : Q → ℕ} {f : ∀ q, Bytes → σ → R q × σ}

theorem run_empty (c : Comp Q R α) (s : σ) : ∀ o ∈ runPure (onTape w f) c ([], s), o.2.1 = [] := by
  induction c generalizing s with
  | pure a => rintro _ ⟨⟩; rfl
  | sample => simp [runPure]
  | query q k ih => simpa [runPure, onTape] using ih _ _

theorem onTape_append {q x} (hx : x.length = w q) (y s) : onTape w f q (x ++ y, s) = ((f q x s).1, y, (f q x s).2) := by
  have := next_append (x := x) y
  have d : (x ++ y).drop x.length = y := List.drop_left
  rw [hx] at this d
  simp only [onTape, this, d]

theorem tape_spare (c : Comp Q R α) (s : σ) :
    ∃ m, ∀ t : Bytes, m ≤ t.length → ∀ o ∈ runPure (onTape w f) c (t, s), o.2.1 ≠ [] := by
  induction c generalizing s with
  | pure a => exact ⟨1, by rintro t ht _ ⟨⟩ rfl; simp at ht⟩
  | sample => exact ⟨0, by simp [runPure]⟩
  | query q k ih =>
    choose n hn using fun x : List.Vector Byte (w q) => ih (f q x.1 s).1 (f q x.1 s).2
    refine ⟨w q + Finset.univ.sup n, fun t ht => ?_⟩
    have hx : (t.take (w q)).length = w q := by rw [List.length_take]; omega
    rw [← List.take_append_drop (w q) t, runPure, onTape_append hx]
    refine hn ⟨_, hx⟩ _ ((Finset.le_sup (f := n) (Finset.mem_univ _)).trans ?_)
    rw [List.length_drop]; omega

theorem tape_exact (c : Comp Q R α) (s : σ) (m : ℕ) (hs : ∀ t, (runPure (onTape w f) c (t, s)).isSome)
    (hm : ∀ t : Bytes, t.length = m → ∀ o ∈ runPure (onTape w f) c (t, s), o.2.1 ≠ []) :
    ((bytes m).map fun t => (runPure (onTape w f) c (t, s)).map fun o => (o.1, o.2.2)) =
      (c.run (fun q s => (bytes (w q)).map (f q · s)) s).map some := by
  induction c generalizing s m with
  | pure a => exact (PMF.map_const _ (some (a, s))).trans (PMF.pure_map some (a, s)).symm
  | sample p k => simpa [runPure] using hs []
  | query q k ih =>
    have hw : w q ≤ m := by
      by_contra hc
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (hs (List.replicate m 0))
      have : (List.replicate m (0 : Byte)).drop (w q) = [] := List.drop_eq_nil_of_le (by simp; omega)
      have ho' := ho
      simp only [runPure, onTape, this] at ho'
      exact hm _ (by simp) o ho (run_empty (w := w) (f := f) _ _ o ho')
    obtain ⟨m, rfl⟩ : ∃ m', m = w q + m' := ⟨m - w q, by omega⟩
    rw [bytes_add, Comp.run_query, PMF.map_bind, PMF.map_bind, PMF.bind_map]
    refine bind_congr_support _ fun x hx => ?_
    have e := onTape_append (f := f) (mem_bytes.1 hx)
    rw [Function.comp_apply, ← ih _ _ m (fun y => by simpa only [runPure, e] using hs (x ++ y))
      (fun y hy => by simpa only [runPure, e] using hm (x ++ y) (by simp [mem_bytes.1 hx, hy])), map_comp]
    simp only [Function.comp_def, runPure, e]
end

variable {𝒪 : List Byte → Block} {Leak G α : Type} {RG : G → Type} {M : Model Bytes H} {S : Scheme Bytes H Leak}
  (c : Coins S 𝒪) (hard : Stretch → Bytes → Bytes → Bytes)

theorem Agrees.draw {R : β → β' → Prop} {r p} (h : Agrees (c.ans hard) R r p) (l) :
    Lift (fun b a => ∃ x, a = some (x, b.2) ∧ R x b.1) 0 ((p.sim (world S hard) l).eval 𝒪) (Run.draw r l) := by
  have same : ∀ t, (∀ o ∈ r (t, l), o.2.1 ≠ []) ↔ ∀ o ∈ runPure (c.ans hard) p (t, l), o.2.1 ≠ [] := fun t => by
    obtain ⟨a, b, s, e, e', -⟩ := h (t, l)
    rw [← Coins.exec_eq, e, e']; simp
  obtain ⟨m, hm⟩ := tape_spare (w := c.need) (f := c.call hard) p l
  have hn := Nat.sInf_mem (s := {m | ∀ t : Bytes, t.length = m → ∀ o ∈ r (t, l), o.2.1 ≠ []})
    ⟨m, fun t ht => (same t).2 (hm t ht.ge)⟩
  have := tape_exact p l (r.need l) (fun t => by
    obtain ⟨a, b, s, -, e', -⟩ := h (t, l)
    rw [← Coins.exec_eq, e']; rfl) fun t ht => (same t).1 (hn t ht)
  simp only [← c.call_law, ← Comp.eval_sim] at this
  have l1 : Lift (fun b o => some b = o) 0 ((p.sim (world S hard) l).eval 𝒪) _ := Lift.of_map_eq this.symm
  have l2 := Lift.of_map (Φ := fun o a => ∃ b x, o = some b ∧ a = some (x, b.2) ∧ R x b.1) (bytes (r.need l))
    (fun t => (runPure (c.ans hard) p (t, l)).map fun o => (o.1, o.2.2))
    (fun t => (r (t, l)).map fun o => (o.1, o.2.2)) fun t _ => by
      obtain ⟨a, b, s, e, e', x⟩ := h (t, l)
      rw [← Coins.exec_eq, e, e']; exact ⟨_, a, rfl, rfl, x⟩
  refine (l1.trans l2).mono ?_ (by simp)
  rintro b a ⟨_, rfl, b', x, e, g⟩
  cases e; exact ⟨x, g⟩

/-- One step: the same coins, then code and program that agree. -/
inductive Step (ans : ∀ q : Call K St SK, η → q.Ans × η) (R : β → β' → Prop) : PMF (Run η β) → Hon K St SK β' → Prop
  | det {r p} : Agrees ans R r p → Step ans R (PMF.pure r) p
  | coin {ι : Type} (D : PMF ι) {r : ι → Run η β} {p : ι → Hon K St SK β'} :
      (∀ i ∈ D.support, Agrees ans R (r i) (p i)) → Step ans R (D.map r) (.sample D p)

theorem Step.draw {R : β → β' → Prop} {r p} (h : Step (c.ans hard) R r p) (l) :
    Lift (fun b a => ∃ x, a = some (x, b.2) ∧ R x b.1) 0 ((p.sim (world S hard) l).eval 𝒪) (r.bind (·.draw l)) := by
  cases h with
  | det h => rw [PMF.pure_bind]; exact h.draw c hard l
  | coin D h => rw [PMF.bind_map]; exact Lift.bind_same D fun i hi => (h i hi).draw c hard l

/-- The code game `cg` follows `g` through states related by `R`. -/
structure Follows (ans : ∀ q : Call K St SK, η → q.Ans × η) (cg : CodeGame η G RG α) (g : Game G RG α)
    (R : cg.σ → g.σ K St SK → Prop) : Prop where
  init : Agrees ans R cg.init g.init
  step : ∀ q s s', cg.small q → R s s' → Step ans (fun a b => a.1 = b.1 ∧ R a.2 b.2) (cg.step q s) (g.step q s')
  tick : ∀ n s s', R s s' → R (cg.tick n s) (g.tick n s')
  judge : ∀ a s s', R s s' → cg.judge a s = g.judge a s'

/-- **The code plays the game**, and never crashes. -/
theorem Follows.play {cg : CodeGame (Bytes × List Leak) G RG α} {g : Game G RG α} {R}
    (h : Follows (c.ans hard) cg g R) (hM : M.Fixed 𝒪) (A : Adv M Leak G RG α) :
    cg.play A = (g.play S hard (cg.clip A)).map some := by
  classical
  suffices l : Lift (fun a b => some a = b) 0 (g.play S hard (cg.clip A)) (cg.play A) by
    simpa [PMF.map_id] using (Final.Lift.eq_of l (u := some) (v := id) fun _ _ e => e).symm
  refine run_lift_of fun t => ?_
  simp only [Comp.run_bind, hM.hon, Comp.run_coin, PMF.bind_map, Function.comp_def, CodeGame.clip, Comp.sim_subst]
  refine Final.Lift.bind0 (h.init.draw c hard []) ?_
  rintro ⟨s', l⟩ - _ ⟨s, rfl, hs⟩
  simp only [Comp.run_map, Comp.run_sim, PMF.map_comp]
  refine Lift.map_iff ((Comp.run_lift_zero
    (fun x y => ∃ s, y.1 = some (s, x.1.2) ∧ R s x.1.1 ∧ x.2 = y.2) ?_ A ⟨s, rfl, hs, rfl⟩).mono ?_ le_rfl)
  · rintro (q | q | q) ⟨⟨s', l⟩, t⟩ ⟨_, _⟩ ⟨s, rfl, hs, rfl⟩ <;>
      simp only [Comp.compose, CodeGame.oracle, Comp.sim_ask, Comp.run_map, Comp.run_ask, PMF.map_comp]
    · exact Lift.of_map _ _ _ fun _ _ => ⟨rfl, _, rfl, h.tick _ _ _ hs, rfl⟩
    · by_cases e : cg.small q
      · simp only [e, if_true, not_true, if_false, Comp.sim_ask, hM.hon, Comp.eval_map, Comp.run_map, Comp.run_coin,
          PMF.map_comp]
        refine Lift.map_iff (((h.step q s s' e hs).draw c hard l).mono ?_ le_rfl)
        rintro ⟨⟨a, b⟩, l'⟩ _ ⟨⟨x, y⟩, rfl, rfl, g⟩
        exact ⟨rfl, _, rfl, g, rfl⟩
      · simp only [e, if_false, not_false_iff, if_true]
        exact Lift.map_iff (Lift.pure ⟨rfl, _, rfl, hs, rfl⟩)
    · exact Lift.map_iff (Lift.pure ⟨rfl, _, rfl, hs, rfl⟩)
  · rintro ⟨a, ⟨s', l⟩, t⟩ ⟨_, _, _⟩ ⟨rfl, s, rfl, hs, -⟩
    exact congrArg some (h.judge _ _ _ hs).symm

theorem clip_cost {η} (cg : CodeGame η G RG α) {A : Adv M Leak G RG α} {w n} (h : A.Cost w n) : (cg.clip A).Cost w n := by
  refine Comp.Cost.subst ?_ h
  rintro (q | q | q)
  · exact .ask _
  · dsimp only; split
    · exact .ask _
    · exact .pure _ _
  · exact .ask _

end Sylvanite.Impl.Pw
