import Rime.Counted.Proof.Signing.Stub
import Rime.Counted.Proof.Upper.ServeBase
open Cost
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Rime.Counted.Upper
open Classical Finset Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog call)
open Cost.Data (code)
open scoped ENNReal
open Rime.Counted.Protocol
variable {x : Caps} {θ : Ghost x} {φ : Fees} {E : Library} {δ : ℝ≥0∞} {v : Val} {c c' c'' c₁ c₂ c₃ c₄ : Code} {a a' b k m n n' n'' n₁ n₂ n₃ n₄ s : ℕ}
  {α β : Type} {J : Port (Keygen.Op x.T) Keygen.Op.Reply} [U : Under J θ φ] [L : Lends E x φ] {i j : Party x.G}

instance viaPub : Via E δ J v pub (oraPort θ φ) (.num 0) pubC 1 :=
  ⟨num 0, 1, rfl, le_rfl, Vias.of (fun _ _ ⟨_, e, _⟩ => by cases e) fun z u ⟨_, e, h⟩ => by
    cases e; exact ⟨_, ex_pub h, by have := U.ora z; change _ ≤ oraFee θ φ z; omega⟩⟩
def signP (x : Caps) : Price := (stepPrice x.ρ).through answering
include L in
omit U in
theorem ex_sign {g : Group x.G} {t : Rime.Share x.G} {r : Room} {y : Masked.Req x.ρ x.W} {l} (h : Ev E v (g, t, r, y, l) (stepIn φ.β) c n) :
    _root_.Cost.Ex E δ (askPort θ (answering.at φ)) v (Masked.step g t r y l) (stepped φ.β y) (.comp (step_made x).code c) (n + (signP x).at φ + 1) := by
  rw [signP, Price.through_at]; exact Ex.step (L.rates answering) h (t := ⟨fun _ _ => id⟩)
instance evGid {g : Group x.G} [h : Ev E v g (sized a) c n] : Ev E v g.gid (sized 514) (.comp .fst c) (n + 1 + 1) :=
  h.comp fun _ e => ⟨_, _, rfl, by rw [e.1]; exact fits g.gid, le_rfl⟩
def relogged (s : Keygen.Up x.T) (f : ℕ × ℕ → x.T.Link) (l : Log x) : Keygen.Up x.T := { s with links := f, log := l }
def relogP (x : Caps) : Price := { a := 159 }
theorem relog_made (x : Caps) : Made 259 fun c => Given x fun E φ θ _ _ => ∀ j (s : Keygen.Up x.T) f l t u w
    [Has (state θ φ j) s t] [Has (table linked) f u] [Has (logAt (2 * j + 2)) l w],
    Ev E (pair t (pair u w)) (relogged s f l) (state θ φ (j + 1)) c ((relogP x).at φ) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ J U j s f l t u w hs _ _ => ?_, ?_⟩
  · apply Ev.le
    · apply Ev.as (r := upOf θ φ (j + 1)) (e := (s.params, s.insts.length, starts s, Other s, instAt s, firstAt s.firsts, s.mine, s.run,
        s.signers.length, signerAt s, f, l)) (hr := fun _ g => ⟨hs.out.next.1, g⟩)
      exact evBoth Ev.want (evBoth Ev.want (evBoth Ev.want (evBoth Ev.want (evBoth Ev.want (evBoth Ev.want (evBoth Ev.want (evBoth Ev.want
        (evBoth Ev.want (evBoth Ev.want (evBoth Ev.want (Ev.as (r := logAt (2 * j + 2)) Ev.want fun _ g => g.mono (by omega))))))))))))
    · rcases hold_cases x with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> simp only [relogP, Price.add_at, Price.times_at, h, wd_eq, imageSteps, blockSteps] <;>
        exact paid₀ (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
include U L in
theorem ev_relog {s : Keygen.Up x.T} {f l} (h : Ev E v s (state θ φ k) c n) (h' : Ev E v f (table linked) c' n') (h'' : Ev E v l (logAt (2 * k + 2)) c'' n'') :
    Ev E v (relogged s f l) (state θ φ (k + 1)) (.comp (relog_made x).code (.pair c (.pair c' c''))) (n + (n' + n'' + 1) + 1 + ((relogP x).at φ) + 1) :=
  (h.two (h'.two h'')).comp fun _ ⟨t, _, e, g₁, u, w, e', g₂, g₃⟩ => e ▸ e' ▸
    have := Has.mk g₁; have := Has.mk g₂; have := Has.mk g₃
    (relog_made x).spec E φ θ 0 J k s f l t u w
variable {y : Masked.Req x.ρ x.W}
omit U L in
theorem rep_size (row : x.ρ ∈ Rime.rows) : ∀ {y : Masked.Req x.ρ x.W} (o : Option y.Rep), (code o).size ≤ 2 ^ 23 - 2 ^ 17
  | _, none => by change 1 ≤ _; norm_num
  | .offer, some z => by have := dig_size z; change 2 + (code (α := Dig) z).size + 1 ≤ _; omega
  | .commit .., some z => by
    have := dig_size z.1; have := dig_size z.2.2; have := (smallWraps (H := ⟨row⟩)).out z.2.1
    change 2 + ((code z.1).size + ((code (α := Masked.Wraps x.ρ) z.2.1).size + (code z.2.2).size + 1) + 1) + 1 ≤ _; omega
  | .reveal .., some z => by have := Small.out (α := Seed) z; change 2 + (code (α := Seed) z).size + 1 ≤ _; omega
  | .sign .., some z => by
    have := size_list (b := 32004) (f := z) fun k => by
      rcases z k with _ | w
      · change 1 ≤ _; omega
      · have := size_list (f := w) fun i => fq_size (w i); change 2 + (code w).size + 1 ≤ _; omega
    have := (row_facts _ row).2.2.2.1
    change 2 + (code (α := Fin x.ρ.K → Option (Vec 5 Fq)) z).size + 1 ≤ _; omega
def answered (y : Masked.Req x.ρ x.W) : _root_.Cost.Rep (Option (Option y.Rep × List (Note x.G))) := maybe (both (sized (2 ^ 23 - 2 ^ 17)) brief)
include U L in
theorem ex_request {l : ℕ × ℕ} {b : Bool} (h : Ev E v (Keygen.Op.request (T := x.T) i l b y) (sized (φ.β + 2 ^ 10)) c n) (hl : l.2 < 2 ^ 300) :
    _root_.Cost.Ex E δ J v (call (Keygen.Op.request (T := x.T) i l b y)) (answered y) (.comp .ask c) (n + (φ.β + 2 ^ 10) + φ.req + 1) :=
  (ex_op h Bool.false_ne_true le_rfl hl).mono (fun o w g => by
    obtain ⟨rfl, g⟩ := g
    cases o with
    | none => rfl
    | some z => exact ⟨rfl, ⟨rfl, rep_size L.row z.1⟩, rfl, (g z rfl).2⟩) (by have := U.heavy (.request i l b y) rfl; omega)
def bySigner (n l : ℕ) (y : Masked.Req x.ρ x.W) (s : Keygen.Up x.T) (z : Group x.G × Rime.Held x.G) : Mid x.T (Option y.Rep × Keygen.Up x.T) :=
  (fun o => (o.1, relogged s (Function.update s.links (n, l) o.2.1) (o.2.2.map (fun t => (z.1.gid, z.2.i, t)) ++ s.log))) <$>
    ((Masked.step z.1 z.2.toShare (Rime.room s.log z.1.gid) y (s.links (n, l))).via (z.2.answer (T := x.T))).via pub
def byBox (n l : ℕ) (y : Masked.Req x.ρ x.W) (s : Keygen.Up x.T) (z : Dig × Party x.G) : Mid x.T (Option y.Rep × Keygen.Up x.T) :=
  call (Keygen.Op.request (T := x.T) z.2 (n, l) (Rime.room s.log z.1).offer y) >>= fun o => pure (Option.elim (α := Option y.Rep × List (Note x.G)) o (none, s)
    fun q => (q.1, relogged s s.links (q.2.map (fun t => (z.1, z.2, t)) ++ s.log)))
omit U L in
theorem request_eq (r n l : ℕ) (s : Keygen.Up x.T) : serve (G := x.G) (T := x.T) x.U x.dl r (.request n l y) s =
    s.signers[n]?.elim (pure (none, s)) (Sum.elim (bySigner n l y s) (byBox n l y s)) := by
  unfold serve; dsimp only
  rcases s.signers[n]? with _ | ⟨g, a⟩ | ⟨g, a⟩
  · rfl
  · rfl
  · exact congrArg (Prog.bind _) (funext fun o => by cases o <;> rfl)
def requestP (x : Caps) : Price := Price.add { a := 19000, β := 6, req := 1 } (Price.times (1) (signP x))
theorem serveRequest_made (x : Caps) : Made 291000 fun c => Given x fun E φ θ δ J => ∀ r j n l y v (s : Keygen.Up x.T) t,
    (callPort θ φ).call (.request n l y) (.inl v) → state θ φ j s t → j < 2 ^ 290 →
    _root_.Cost.Ex E δ J (pair v t) (serve (G := x.G) (T := x.T) x.U x.dl r (.request n l y) s) (both ((callPort θ φ).reply (.request n l y)) (state θ φ (j + 1))) c ((requestP x).at φ) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ J U r j n l y v s t hv hs hj => ?_, ?_⟩
  · obtain ⟨⟨rfl, hb⟩, hl⟩ := held_call hv
    have hb : 4 + ((code n).size + ((code l).size + (code y).size + 1) + 1) + 1 ≤ φ.β + 400 := by
      have z : Nat.size 5 = 3 := by decide +kernel
      change Nat.size 5 + 1 + ((code n).size + ((code l).size + (code y).size + 1) + 1) + 1 ≤ _ at hb; omega
    have : Has (state θ φ j) s t := ⟨hs⟩
    have : Has (sized (φ.β + 400)) n (code n) := ⟨rfl, by omega⟩
    have : Has (sized 301) l (code l) := ⟨rfl, Nat.succ_le_succ (Nat.size_le.2 hl)⟩
    have : Has (sized (φ.β + 2 ^ 10)) y (code y) := ⟨rfl, by omega⟩
    have nothing {v c m} (h : Ev E v s (state θ φ j) c m) : Ev E v ((none : Option y.Rep), s) (both (sized (2 ^ 23 - 2 ^ 17)) (state θ φ (j + 1)))
        (.pair (.num 0) c) (1 + m + 1) := evBoth ⟨_, _, rfl, ⟨rfl, rep_size (y := y) L.row none⟩, le_rfl⟩ (h.as fun _ => state.next)
    change _root_.Cost.Ex E δ J (pair (pair (num 5) (pair (code n) (pair (code l) (code y)))) t) _ _ _ _
    rw [request_eq]
    apply Ex.mono (r := both (sized (α := Option y.Rep) (2 ^ 23 - 2 ^ 17)) (state θ φ (j + 1)))
    · apply Ex.caseOption (fun o => o.elim (pure (none, s)) (Sum.elim (bySigner n l y s) (byBox n l y s)))
      · exact inferInstance
      · exact Ex.pure (h := nothing inferInstance)
      intro q
      apply Ex.caseSum (Sum.elim (bySigner n l y s) (byBox n l y s))
      · exact ev_snd q.ok
      · intro z; change _root_.Cost.Ex _ _ _ _ (bySigner n l y s z.a) _ _ _; unfold bySigner
        apply mapP (r := stepped φ.β y)
        · apply viaP viaPub; apply viaP viaAnswer
          exact ex_sign (evBoth Ev.want (evBoth Ev.want (evBoth Ev.want (evBoth Ev.want Ev.want))))
        · exact fun o => evBoth inferInstance (ev_relog (J := J) inferInstance Ev.want Ev.want)
      · intro z; change _root_.Cost.Ex _ _ _ _ (byBox n l y s z.a) _ _ _; unfold byBox
        apply thenP (r := answered y)
        · apply ex_request (hl := hl)
          refine Ev.as (Ev.wantCode (e := (27, z.a.2, (n, l), (Rime.room s.log z.a.1).offer, y))) fun _ g => ⟨g.1, ?_⟩
          have := Snug.out (E := E) z.a.2; have := Small.out (Rime.room s.log z.a.1).offer
          rw [g.1]; simp only [pair_size]; have z : Nat.size 27 = 5 := by decide +kernel
          change Nat.size 27 + 1 + _ + 1 ≤ _; omega
        · intro o; apply pureP
          apply Ev.caseOption (fun o : Option (Option (Masked.Req.Rep y) × List (Note x.G)) =>
            Option.elim o (none, s) fun q => (q.1, relogged s s.links (q.2.map (fun t => (z.a.1, z.a.2, t)) ++ s.log)))
          · exact ev_snd o.ok
          · exact nothing inferInstance
          · intro q; dsimp only [Option.elim]; exact evBoth inferInstance (ev_relog (J := J) inferInstance Ev.want Ev.want)
    · exact fun _ _ h => h
    · have : ∀ A B, Bill φ A B (2 * j).size { a := 291 } 0 0 := fun _ _ =>
        ⟨by have := Nat.size_le.2 (show 2 * j < 2 ^ 291 by omega); simp only [Price.at]; omega⟩
      rcases hold_cases x with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> simp only [requestP, relogP, Price.add_at, Price.times_at, h, wd_eq, imageSteps, blockSteps] <;>
        exact paid₁ (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Upper
