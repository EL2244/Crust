import Graupel.Proof.Delivery.TieRunKeys
import Graupel.Proof.Delivery.TieRunShortD
open Common Graupel.Control
/-! # Graupel: the plain probe holds whenever the short program says so -/
noncomputable section
namespace Graupel.Luck.Tie
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Live
open Common (avg)
open Common.Hop (avg_le_avg avg_const fixed_bind bind_true)
open Graupel.Proof.Text (fixed_sample)

theorem fixed_ora {α : Type} (G : (c : Calls) → c.Ans) (p : Prog Oracle Oracle.Ans α) :
    fixed G (p.via ora) = fixed (fun z => G (.inr z)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact ih _
theorem sure_support {Z α : Type} {V : Z → Type} {g : (z : Z) → V z} {p : Prog Z V α} {P : α → Prop} (h : Sure g p P) :
    ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => intro b m; exact (PMF.mem_support_pure_iff _ _).1 m ▸ h
  | draw q k ih =>
    intro a m
    obtain ⟨b, hb, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m
    exact ih b (h b hb) a m
  | ask z k ih => exact ih _ h

theorem fixed_true {Z : Type} {V : Z → Type} {g : (z : Z) → V z} {p : Prog Z V Bool} (h : Sure g p (· = true)) :
    fixed g p true = 1 := by rw [fixed_of_sure h, PMF.pure_apply_self]
theorem fixed_false {Z : Type} {V : Z → Type} {g : (z : Z) → V z} {p : Prog Z V Bool} {P : Prop}
    (h : Sure g p fun b => b = true → P) (no : ¬ P) : fixed g p true = 0 := by
  rw [fixed_of_sure (v := false) (h.mono fun b e => eq_false_of_ne_true fun y => no (e y))]
  exact PMF.pure_apply_of_ne _ _ nofun
theorem fixed_then {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) (p : Prog Z V α) (f : α → Prog Z V Bool) :
    fixed g (p >>= f) true = avg (fixed g p) fun a => fixed g (f a) true := by rw [fixed_bind, bind_true]
theorem fixed_served {Q Z α β σ : Type} {R : Q → Type} {V : Z → Type} (g : (z : Z) → V z) (H : (x : Q) → σ → Prog Z V (R x × σ))
    (p : Prog Q R α) (f : α → Prog Q R β) (l : β × σ → Prog Z V Bool) (s : σ) : fixed g ((p >>= f).serve H s >>= l) true =
      avg (fixed g (p.serve H s)) fun y => fixed g ((f y.1).serve H y.2 >>= l) true := by
  have serve : (p >>= f).serve H s = p.serve H s >>= fun r => (f r.1).serve H r.2 := Law.serve_bind ..
  rw [serve, LawfulMonad.bind_assoc, fixed_then]

/-- Two programs with one first step and one first draw, which then draw on their own. -/
theorem drawn_le {Z Z' α β γ δ : Type} {V : Z → Type} {V' : Z' → Type} {g : (z : Z) → V z} {g' : (z : Z') → V' z}
    {p : Prog Z V α} {p' : Prog Z' V' α} (same : fixed g p = fixed g' p') (q : PMF β) (r : PMF γ) (r' : PMF δ)
    (f : α → β → γ → Prog Z V Bool) (f' : α → β → δ → Prog Z' V' Bool)
    (h : ∀ a ∈ (fixed g' p').support, ∀ b d, avg r (fun c => fixed g (f a b c) true) ≤ fixed g' (f' a b d) true) :
    fixed g (p >>= fun a => sample q >>= fun b => sample r >>= fun c => f a b c) true ≤
      fixed g' (p' >>= fun a => sample q >>= fun b => sample r' >>= fun d => f' a b d) true := by
  simp only [fixed_then, fixed_sample, same]
  exact avg_le_avg fun a m => avg_le_avg fun b _ => (avg_const r' _).ge.trans (avg_le_avg fun d _ => h a m b d)

variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {t : Task} {I : Finset Attempt} {msg : Bytes} {a : Attempt}
theorem firstRounds_start (pk : PK) : firstRounds F T N pk t I msg = Control.round F T N 0 (.inl (.other (.inl t))) t.signers.toList >>= fun r =>
    (prepRest F T N t r >>= fun b => (b, ·) <$> Control.round F T N 1 (.inl (.sign (request T N pk t b.1 I msg))) t.signers.toList) >>=
      tailK F T N pk t I msg := by
  rw [firstRounds_split, requested, prepare_eq, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
  exact bind_congr fun _ => (LawfulMonad.bind_assoc ..).symm
/-- For the dealer's draws, the short program on drawn strings is below the run. -/
theorem short_le (few : #C < T) (many : T ≤ #t.signers) (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C) (any : I.Nonempty)
    (has : ∀ a ∈ I, t.Has a) (inside : a ∈ I) (G : (c : Calls) → c.Ans) {κ : Keys} (key : κ.table.t = _root_.Common.image κ.table.A κ.s)
    (co : Fin (T - 1) → RQ) (K : Party × Party → Key) :
    avg (strings t.signers.toList) (fun u => fixed G (short F T N t msg a κ co u) true) ≤ fixed (fun z => G (.inr z))
      ((firstRounds F T N κ.table.pk t I msg).serve (hostOf F (fixedPrims F C K fun c => G (.inl c)) T N)
        ((dealtAt F T N κ co).start F C, ()) >>= fun y => (plainProbe F T N κ t y.1 y.2.1 a).via (settleCalls fun c => G (.inl c)))
      true := by
  have start := shape_start (F := F) (T := T) (N := N) (C := C) (dealtAt F T N κ co)
  have len : t.signers.toList.length ≤ 128 := by simpa using card_le_univ t.signers
  rw [firstRounds_start]
  refine le_of_le_of_eq ?_ (fixed_served ..).symm
  refine round1_avg (F' := fixedPrims F C K fun c => G (.inl c)) (g := fun z => G (.inr z)) (t := t) t.signers.toList
    t.signers.nodup_toList (w := (dealtAt F T N κ co).start F C) (fun j m c => (good j (mem_toList.1 m)).2 ((start.corrupt j).1 c))
    (fun j _ c s => start.started _ _ _ s) (by have := start.short; omega) (fun _ _ => rfl)
    (fun j m => ⟨rfl, mem_toList.1 m, many, fun i n => (good i n).1⟩) _
    (fun y => fixed (fun z => G (.inr z)) (((prepRest F T N t y.1 >>= fun b => (b, ·) <$>
      Control.round F T N 1 (.inl (.sign (request T N κ.table.pk t b.1 I msg))) t.signers.toList) >>= tailK F T N κ.table.pk t I msg).serve
        (hostOf F (fixedPrims F C K fun c => G (.inl c)) T N) (y.2, ()) >>= fun y =>
      (plainProbe F T N κ t y.1 y.2.1 a).via (settleCalls fun c => G (.inl c))) true) fun u r w began => ?_
  beta_reduce
  by_cases ev : shortEv F T N (fun z => G (.inr z)) (fun c => G (.inl c)) t κ u co a msg
  · have one := fixed_true (sure_rest K few many good any has inside key began ev)
    with_reducible exact (PMF.coe_le_one ..).trans_eq one.symm
  · with_reducible exact (fixed_false (sure_short F T N t κ u co a msg G) ev).trans_le zero_le

theorem shortLe : ShortLe := fun E F T N C t I msg few many good any has a _ inside G => by
  have each κ (m : κ ∈ (fixed (fun z => G (.inr z)) keyGen).support) co K :=
    short_le (F := F) (msg := msg) few many good any has inside G (κ := κ) (sure_support sure_key κ m) co K
  have all := drawn_le (fixed_ora G keyGen) (unif _) _ (unif _) _ _ each
  unfold shortRun eRun
  with_reducible exact all

theorem runs : Runs := fun E F T N C t I msg few many good any has a most inside =>
  plainGe E F T N C t I msg few many good any has a _ most inside (shortLe E F T N C t I msg few many good any has a most inside)
end Graupel.Luck.Tie
