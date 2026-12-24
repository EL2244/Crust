import Flurry.Witness.HonestSign
import Common.Tools.Prog
import Flurry.Proof.Rows
/-! # The honest coordinator in the game with ideal set-up -/
noncomputable section
open Common
namespace Flurry.Wit
open Classical Finset Function

section
variable {G : Setting} {g : (z : Bytes ⊕ GIn G) → Low G z} {rho : Rho} {A : Mat}
variable (g rho A) in
/-- The calls run to their end against the parties' steps, and P holds of the result and the state. -/
def Straight {α : Type} (p : OptionT (Prog (Call G) Call.Reply) α) (s : Mem G × Secrets G) (P : α → Mem G × Secrets G → Prop) : Prop :=
  On g (fun r => ∃ a, r.1 = some a ∧ P a r.2) (p.run.serve (fun x => (step (own' A) rho A x).run) s)
/-- A coordinator that calls the game directly and stops at the first refusal. -/
def direct (g : (z : Bytes ⊕ GIn G) → Low G z) (rho : Rho) (A : Mat) (ok : Call G → Prop) :
    Judge (M := OptionT (Prog (Call G) Call.Reply)) (fun x => OptionT.mk (call x)) g rho A ok where
  W := Straight g rho A
  bind {_ _ p f s P} h := by
    rw [Straight, OptionT.run_bind, Option.elimM, serve_bind', on_bind]
    exact On.mono h (by rintro ⟨_, t⟩ ⟨a, rfl, h⟩; exact h)
  pure h := ⟨_, rfl, h⟩
  ask _ h := by rw [Straight, OptionT.run_mk, serve_call]; exact h
theorem on_odds {𝒜 : Player G (Forgery G)} {E : Forgery G → Prop → Mem G → Prop}
    (h : ∀ A p rho, On g (fun r => E r.1 (Strong.okBy (fv g) r.1.pk r.1.msg r.1.sig ∧ r.1.r.pk = r.1.pk.encode ∧
      (r.1.pk.rho = rho → r.1.pk.A = A)) r.2.1)
      ((𝒜 rho A).serve (fun x => (step (real A) rho A x).run) (.empty, ⟨(pairKey · p), 0, 0, 0⟩))) :
    On g (fun a => a) (do
      let A ← sample (unif Mat); let p ← sample (unif _)
      play (real A) A ⟨(pairKey · p), 0, 0, 0⟩ 𝒜 (reading (real A) A fun f ok _ m _ => E f ok m)) :=
  fun A _ p _ rho _ => (on_bind _ _).2 ((on_bind _ _).2 ((h A p rho).mono fun _ hr => hr))
end
variable {P : ℕ} {π1 π2 : ℝ} {piece : PMF Pair} {row : ℕ → Row}
  {g : (z : Bytes ⊕ GIn (group P π1 π2 piece row)) → Low (group P π1 π2 piece row) z} {rho : Rho} {A : Mat}
variable (g rho A) in
/-- What holds after both runs: the key is vouched for, and the session on the message 0 is done. -/
def Ended (k : Made (group P π1 π2 piece row)) (sg : Sig) (m : Mem (group P π1 π2 piece row)) : Prop :=
  k.r.pk = PK.encode ⟨rho, A, high k.t⟩ ∧ m.Backs k.r ∧ (∃ e, m.keys 2 = some e ∧ e.nu = none) ∧
  (∃ ct ∈ complete m k.r [0], ct.S = {0, 1} ∧ ∀ i ∈ ct.S, (i, ct) ∈ m.answered) ∧ (∀ e ∈ m.revealed, e.2.2.1 = [0]) ∧
  (Easy P piece row → Strong.okBy (fv g) ⟨rho, A, high k.t⟩ [0] sg)
theorem Done.ended {k m₀ sg m} (h : Done g rho A k [0] m₀ sg m) (e : k.r.pk = PK.encode ⟨rho, A, high k.t⟩) (b : m₀.Backs k.r) :
    Ended g rho A k sg m := by
  obtain ⟨v, n, ⟨ct, s, r, a0, a1⟩, ok⟩ := h
  refine ⟨e, by rwa [Mem.Backs, v], n, ⟨ct, ⟨s ▸ two (show (0 : Fin 3) ≠ 1 by decide), ⟨0, by rw [s]; exact (by decide : (0 : Fin 3) ∈ ({0, 1} \ {2} : Finset (Fin 3)))⟩,
    fun i hi => pairAll (P := fun i => (i, k.r, [0], ct) ∈ m.revealed) (r ▸ .tail _ (.head _)) (r ▸ .head _) i (s ▸ (mem_sdiff.1 hi).1)⟩,
    s, s ▸ pairAll (P := fun i => (i, ct) ∈ m.answered) a0 a1⟩, fun e he => ?_, ok⟩
  rw [r] at he
  rcases he with _ | ⟨_, _ | ⟨_, he⟩⟩
  · rfl
  · rfl
  · cases he
theorem Keyed.vouch {nm K pr k m s} (h : Keyed g rho A nm K pr k m s) : (∀ i ∈ ({0, 1} : Finset (Fin 3)), ∃ e d, m.keys i = some e ∧
    e.done = some d ∧ (e.made ∧ e.checked) ∧ e.i = i ∧ e.vouch d.1 = k.r) ∧ k.r.pk = PK.encode ⟨rho, A, high k.t⟩ ∧ k.r.D = {0, 1} := by
  obtain ⟨x0, x1, u0, u1, b0, b1, sum, v1, -, -, -, hD, hT, hpk, -, -, -, k0, k1, -⟩ := h
  have e : (⟨{0, 1}, k.r.kid, k.r.pk, []⟩ : Vouch _) = k.r := by rw [← hD, ← hT]
  exact ⟨pairAll ⟨_, _, k0, rfl, ⟨rfl, rfl⟩, rfl, e⟩ ⟨_, _, k1, rfl, ⟨rfl, rfl⟩, rfl, e⟩, hpk, hD⟩
/-- Both runs, with the two vouches between them. -/
theorem both_runs (hB : P ≤ (row 2).B) (p) {β : Type} {f : Made _ → Sig → β} {Post} (h : ∀ k sg m s, Ended g rho A k sg m → Post (f k sg) (m, s)) :
    let ask (x : Call (group P π1 π2 piece row)) : OptionT (Prog _ Call.Reply) x.Value := OptionT.mk (call x)
    Straight g rho A (do
      let k ← keyRun ask rho A; ask (.vouch 0); ask (.vouch 1)
      pure (f k (← signRun ask A k [0]))) (.empty, ⟨(pairKey · p), 0, 0, 0⟩) Post := by
  intro ask
  have hp (m : Mem (group P π1 π2 piece row)) (e : m.named = 0) : pairKey m p = pairKey .empty p := by
    funext i j; simp only [pairKey, e, Mem.empty]
  have hK : pairKey (G := group P π1 π2 piece row) .empty p 1 0 = pairKey .empty p 0 1 := rfl
  let J := direct g rho A fun _ => True
  refine J.bind ?_
  show (direct g rho A Used).W _ ({ Mem.empty with named := 0 }, _) _
  refine key_run (direct g rho A Used) hp hK fun k m s r _ => ?_
  obtain ⟨e0, d0, k0, o0, c0, i0, v0⟩ := r.vouch.1 0 (first ..)
  obtain ⟨e1, d1, k1, o1, c1, i1, v1⟩ := r.vouch.1 1 one'
  refine J.does trivial (do_vouch k0 o0 c0 (J.does trivial (do_vouch k1 o1 c1 (J.bind ?_))))
  show (direct g rho A Used).W _ _ _
  refine sign_run (direct g rho A Used) hp hK hB r fun sg m' s' d => J.pure (h k sg m' s' (d.ended r.vouch.2.1 ⟨e1.i, ?_⟩))
  rw [← v1]; exact .head _
theorem on_getD {G : Setting} {g : (z : Bytes ⊕ GIn G) → Low G z} {β : Type} {p : OptionT (Prog (Call G) Call.Reply) β} {s b} {Q : β × _ → Prop}
    (h : Straight g rho A p s fun a t => Q (a, t)) :
    On g Q (((·.getD b) <$> p.run).serve (fun x => (step (real A) rho A x).run) s) := by
  rw [serve_map, on_map]
  exact On.mono h (by rintro ⟨_, t⟩ ⟨a, rfl, h⟩; exact h)
theorem honestSigns : Honest := fun piece nonce s1 s2 => sure_on fun g => on_odds fun A p rho =>
  on_getD (both_runs (f := fun k sg => (⟨k.r, ⟨rho, A, high k.t⟩, [0], sg⟩ : Forgery _)) (by exact le_rfl) p fun _ _ _ _ ⟨e, b, _, ⟨ct, c, _, a⟩, _, ok⟩ =>
    ⟨⟨ok ⟨le_rfl, rfl, s1, s2⟩, e, fun _ => rfl⟩, b, ct, c, a⟩)

theorem least : ∀ e ∈ Rows.table, 29700 ≤ e.large := by decide
/-- A smaller budget keeps the premises. -/
theorem lower {G : Setting} {e a1 a2 : ℝ} (f : G.Fit e) (k : G.Keeps a1 a2) {B : ℕ} (hB : ∀ D, B ≤ (G.row D).B) :
    let G' : Setting := { G with row := fun D => { G.row D with B := B } }
    G'.Fit e ∧ G'.Keeps a1 a2 := by
  intro G'
  refine ⟨⟨f.few, f.row, f.small, fun x => ?_, fun D x => ?_, f.spread⟩, k.1, fun D => ?_⟩
  · rw [show G'.piece = G.piece from rfl, show G'.π1 = G.π1 from rfl, show G'.π2 = G.π2 from rfl]; exact f.piece x
  · rw [show (G'.row D).nonce = (G.row D).nonce from rfl, Row.wide, show (G'.row D).σ1 = (G.row D).σ1 from rfl,
      show (G'.row D).σ2 = (G.row D).σ2 from rfl, ← Row.wide]
    exact f.nonce D x
  have le : (B : ℝ) ≤ (G.row D).B := by exact_mod_cast hB D
  have w := (f.row D).2.2
  exact ⟨(div_le_div_of_nonneg_right le (show 0 ≤ (G.row D).σ1 ^ 2 - 4 by nlinarith [w.1])).trans_lt (k.2 D).1,
    (div_le_div_of_nonneg_right le (show 0 ≤ (G.row D).σ2 ^ 2 - 4 by nlinarith [w.2])).trans_lt (k.2 D).2⟩
theorem small_fits (B : ℕ) (hB : B ≤ 29700) : (small B).Fit (1 / 2 ^ 77) ∧ (small B).Keeps 25 6 := by
  have := lower (Rows.fit true 3 2 2 {2} (by decide) (by decide) (by decide)) (Rows.keeps true 3 2 2 {2})
    fun D => hB.trans (least _ (Rows.entry_mem D))
  simpa only [Rows.setting, if_true] using this
theorem lives : Lives := by
  refine ⟨small_fits, sure_on fun g => on_odds fun A p rho => on_getD (both_runs (f := fun k _ => (⟨k.r, ⟨rho, A, high k.t⟩, [1], take 48 0, 0, fun _ => false⟩ : Forgery _)) (show 640 ≤ 1280 by decide) p
    fun _ _ _ _ ⟨_, b, n, c, _⟩ => ⟨b, n, c⟩), ?_⟩
  refine pos_on (g := fun | .inl _ => (0 : Out) | .inr x => x.law.support_nonempty.some) (on_odds fun A p rho =>
    on_getD (both_runs (f := fun k _ => (⟨k.r, ⟨rho, A, high k.t⟩, [1], take 48 0, 0, fun _ => false⟩ : Forgery _)) (show 640 ≤ 1280 by decide) p fun _ _ _ _ ⟨e, b, _, _, hr, _⟩ =>
      ⟨⟨⟨?_, congrArg (take 48) rfl⟩, e, fun _ => rfl⟩, b, Set.eq_empty_of_forall_notMem fun ct ⟨_, ⟨i, hi⟩, h⟩ => ?_⟩))
  · exact lt_of_le_of_lt (Finset.sup_le fun i _ => by simp [centred] : _ ≤ 0) (by decide)
  · cases hr _ (h i hi)
end Flurry.Wit
