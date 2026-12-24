import Rime.Counted.Proof.Protocol.Msg
import Rime.Counted.Proof.Upper.Op
open Cost Rime.Counted.Protocol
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
open Cost.Met (bytes_size)
variable {x : Caps} {θ : Ghost x} {φ : Fees} {E : Library} {δ : ℝ≥0∞} {v : Val} {c c' c'' : Code} {a a' b k m n n' n'' s : ℕ} {α β : Type}
  {J : Port (Keygen.Op x.T) Keygen.Op.Reply} [U : Under J θ φ]

theorem cnt_lt (h : Ev E v m (sized a) c n) [u : Le a 301] : m < 2 ^ 300 :=
  let ⟨_, g⟩ := held_of h; Nat.size_le.1 (by have := (sized_num.1 g).2; have := u.out; omega)
abbrev opC (t : ℕ) (c : Code) : Code := .comp .ask (.pair (.num t) c)
theorem exOp [_root_.Cost.Data α] {z : Keygen.Op x.T} {y : α} {f : Bool} (t : ℕ) (h : Protocol.Field E v y s c n) (e : code z = code (t, y)) (l₀ : Lin φ s a b) (l₁ : Le a 0)
    (l₂ : Le b 2097145) (no : z.isOra = false) (nr : ∀ a b c d, z ≠ .request a b c d) (ok : OpOk z) (hf : opHeavy z = f) (ht : t < 32 := by decide) :
    _root_.Cost.Ex E δ J v (call z) ((opPort θ φ).reply z) (opC t c) (n + b + 15 + if f then φ.req else φ.op) := by
  have := l₀.out; have := l₂.out; rw [Nat.le_zero.1 l₁.out] at *
  refine (ex_op (Protocol.tagged t h e ht) (by simp [no]) (by
    cases z <;> first | exact absurd rfl (nr _ _ _ _) | (rw [if_neg Bool.false_ne_true]; omega)) ok).mono (fun _ _ => id) ?_
  cases f
  · have := U.light z (by simp [no]) (by simp [hf]); simp only [Bool.false_eq_true, if_false]; omega
  · have := U.heavy z hf; simp only [if_true]; omega
theorem some_if [_root_.Cost.Data α] {r : _root_.Cost.Rep α} {P : Option α → Prop} (h : ∀ y, P (some y) → r y (code y)) : ∀ o w, coded P o w → maybe r o w
  | none, _, g => g.1
  | some y, w, g => by obtain ⟨rfl, g⟩ := g; exact ⟨rfl, h y g⟩
theorem some_of [_root_.Cost.Data α] {r : _root_.Cost.Rep α} (h : ∀ y, r y (code y)) : ∀ o w, exact o w → maybe r o w :=
  fun o w g => some_if (P := fun _ => True) (fun y _ => h y) o w ⟨g, trivial⟩
instance (priority := 700) fieldSets [L : Lends E x φ] [_root_.Cost.Data α] {f : PieceSet x.G → α} [h : Ev E v f (bySets (sized b)) c n] :
    Protocol.Field E v f (10 * (b + 1) + 1) c n := ⟨h.as fun _ g => by
  obtain ⟨e, u⟩ := code_of_many g; exact ⟨e, u.trans (by have := g.1; gcongr)⟩⟩
instance (priority := 700) fieldPieces [L : Lends E x φ] {f : PieceSet x.G → Pair} [h : Ev E v f (bySets (pairs k)) c n] [u : Le k 9] :
    Protocol.Field E v f (10 * (39427 + 1) + 1) c n :=
  fieldSets (h := h.as fun _ g => many_mono (fun _ _ e => ⟨e.1, e.1 ▸ (e.2.mono u.out).size⟩) g g.1)
instance (priority := 700) fieldListed [L : Lends E x φ] [_root_.Cost.Data α] {f : Party x.G → α} [h : Ev E v f (listed (sized b)) c n] :
    Protocol.Field E v f (5 * (b + 1) + 1) c n := ⟨h.as fun _ g =>
  ⟨listed_exact g, listed_exact g ▸ parties_size L.row fun j => let ⟨_, u⟩ := listed_all g j; u.1 ▸ u.2⟩⟩
section
variable {i j : Party x.G} {d : Dig} {K : Key} {l : List Key} {ct : B 1568} [L : Lends E x φ]
instance opMake {mine : Bool} [h : Protocol.Field E v (m, i, d, mine) s c n] [l₀ : Lin φ s a b] [l₁ : Le a 0] [l₂ : Le b 2097145] [g : Ev E v m (sized a') c' n'] [Le a' 301] :
    _root_.Cost.Ex E δ J v (@OptionT.run (Mid x.T) Key (OptionT.mk (call (Keygen.Op.make m i d mine)))) (maybe (sized 258)) (opC 2 c) (n + b + 15 + φ.op) :=
  (exOp (z := .make m i d mine) 2 h rfl l₀ l₁ l₂ rfl nofun (cnt_lt g) rfl).mono (some_of fun y => fits _) le_rfl
instance opWatch  [h : Protocol.Field E v K s c n] [l₀ : Lin φ s a b] [l₁ : Le a 0] [l₂ : Le b 2097145]  :
    _root_.Cost.Ex E δ J v (@OptionT.run (Mid x.T) Unit (OptionT.mk (call (Keygen.Op.watch K)))) (maybe (any)) (opC 3 c) (n + b + 15 + φ.op) :=
  (exOp (z := .watch K) 3 h rfl l₀ l₁ l₂ rfl nofun (trivial) rfl).mono (some_of fun y => trivial) le_rfl
instance opDealt {r} [h : Protocol.Field E v (m, j, l) s c n] [l₀ : Lin φ s a b] [l₁ : Le a 0] [l₂ : Le b 2097145] [g : Ev E v m (sized a') c' n'] [Le a' 301] [g' : Ev E v l (many r k) c'' n''] [w : Le k 9] :
    _root_.Cost.Ex E δ J v (@OptionT.run (Mid x.T) Dig (OptionT.mk (call (Keygen.Op.dealt m j l)))) (maybe (sized 514)) (opC 6 c) (n + b + 15 + φ.op) :=
  (exOp (z := .dealt m j l) 6 h rfl l₀ l₁ l₂ rfl nofun (⟨cnt_lt g, g'.long.trans w.out⟩) rfl).mono (some_of fun y => fits _) le_rfl
instance opEk  [h : Protocol.Field E v (m, d) s c n] [l₀ : Lin φ s a b] [l₁ : Le a 0] [l₂ : Le b 2097145] [g : Ev E v m (sized a') c' n'] [Le a' 301] :
    _root_.Cost.Ex E δ J v (@OptionT.run (Mid x.T) (B 1568) (OptionT.mk (call (Keygen.Op.ek m d)))) (maybe (sized 12546)) (opC 7 c) (n + b + 15 + φ.op) :=
  (exOp (z := .ek m d) 7 h rfl l₀ l₁ l₂ rfl nofun (cnt_lt g) rfl).mono (some_of fun y => fits _) le_rfl
instance opDec  [h : Protocol.Field E v (m, ct) s c n] [l₀ : Lin φ s a b] [l₁ : Le a 0] [l₂ : Le b 2097145] [g : Ev E v m (sized a') c' n'] [Le a' 301] :
    _root_.Cost.Ex E δ J v (@OptionT.run (Mid x.T) Key (OptionT.mk (call (Keygen.Op.dec m ct)))) (maybe (sized 258)) (opC 8 c) (n + b + 15 + φ.op) :=
  (exOp (z := .dec m ct) 8 h rfl l₀ l₁ l₂ rfl nofun (cnt_lt g) rfl).mono (some_of fun y => fits _) le_rfl
instance opCoinDig  [h : Protocol.Field E v () s c n] [l₀ : Lin φ s a b] [l₁ : Le a 0] [l₂ : Le b 2097145]  :
    _root_.Cost.Ex E δ J v (@OptionT.run (Mid x.T) Dig (OptionT.mk (call (Keygen.Op.coinDig)))) (maybe (sized 514)) (opC 9 c) (n + b + 15 + φ.op) :=
  (exOp (z := .coinDig) 9 h rfl l₀ l₁ l₂ rfl nofun (trivial) rfl).mono (some_of fun y => fits _) le_rfl
instance opStar {ms : Party x.G → ℕ} [h : Protocol.Field E v ms s c n] [l₀ : Lin φ s a b] [l₁ : Le a 0] [l₂ : Le b 2097145] [g : Ev E v ms (listed (sized 301)) c' n'] :
    _root_.Cost.Ex E δ J v (@OptionT.run (Mid x.T) Unit (OptionT.mk (call (Keygen.Op.star ms)))) (maybe (any)) (opC 10 c) (n + b + 15 + φ.op) :=
  (exOp (z := .star ms) 10 h rfl l₀ l₁ l₂ rfl nofun (fun j => let ⟨_, e⟩ := each_of g j; cnt_lt (E := E) (ev_id e)) rfl).mono (some_of fun y => trivial) le_rfl
instance opToss {cs : Party x.G → Key} {ds : Party x.G → Dig} [h : Protocol.Field E v (d, cs, ds) s c n] [l₀ : Lin φ s a b] [l₁ : Le a 0] [l₂ : Le b 2097145]  :
    _root_.Cost.Ex E δ J v (@OptionT.run (Mid x.T) Key (OptionT.mk (call (Keygen.Op.toss d cs ds)))) (maybe (sized 258)) (opC 11 c) (n + b + 15 + φ.op) :=
  (exOp (z := .toss d cs ds) 11 h rfl l₀ l₁ l₂ rfl nofun (trivial) rfl).mono (some_of fun y => fits _) le_rfl
instance opSeen {cs : Party x.G → Key} [h : Protocol.Field E v cs s c n] [l₀ : Lin φ s a b] [l₁ : Le a 0] [l₂ : Le b 2097145]  :
    _root_.Cost.Ex E δ J v (@OptionT.run (Mid x.T) (Key × Dig × Mat) (OptionT.mk (call (Keygen.Op.seen cs)))) (maybe (both (sized 258) (both (sized 514) (sized 192073)))) (opC 12 c) (n + b + 15 + φ.req) :=
  (exOp (z := .seen cs) 12 h rfl l₀ l₁ l₂ rfl nofun (trivial) rfl).mono (some_of fun y => ⟨fits _, fits _, fits _⟩) le_rfl
instance opSend {r} [h : Protocol.Field E v (i, j, d, l) s c n] [l₀ : Lin φ s a b] [l₁ : Le a 0] [l₂ : Le b 2097145] [g' : Ev E v l (many r k) c'' n''] [w : Le k 9] :
    _root_.Cost.Ex E δ J v (@OptionT.run (Mid x.T) (Parcel x.G × Dig) (OptionT.mk (call (Keygen.Op.send i j d l)))) (maybe (both (both (sized (α := B 1568) 12546) payloads) (sized 514))) (opC 13 c) (n + b + 15 + φ.op) :=
  (exOp (z := .send i j d l) 13 h rfl l₀ l₁ l₂ rfl nofun (g'.long.trans w.out) rfl).mono (some_if fun y e => ⟨⟨fits _, rfl, e _ rfl⟩, fits _⟩) le_rfl
instance opTake  [h : Protocol.Field E v (i, j, d, ct) s c n] [l₀ : Lin φ s a b] [l₁ : Le a 0] [l₂ : Le b 2097145]  :
    _root_.Cost.Ex E δ J v (@OptionT.run (Mid x.T) Dig (OptionT.mk (call (Keygen.Op.take i j d ct)))) (maybe (sized 514)) (opC 14 c) (n + b + 15 + φ.op) :=
  (exOp (z := .take i j d ct) 14 h rfl l₀ l₁ l₂ rfl nofun (trivial) rfl).mono (some_of fun y => fits _) le_rfl
instance opKid  [h : Protocol.Field E v i s c n] [l₀ : Lin φ s a b] [l₁ : Le a 0] [l₂ : Le b 2097145]  :
    _root_.Cost.Ex E δ J v (@OptionT.run (Mid x.T) Dig (OptionT.mk (call (Keygen.Op.kid i)))) (maybe (sized 514)) (opC 15 c) (n + b + 15 + φ.op) :=
  (exOp (z := .kid i) 15 h rfl l₀ l₁ l₂ rfl nofun (trivial) rfl).mono (some_of fun y => fits _) le_rfl
instance opIds  [h : Protocol.Field E v (i, j) s c n] [l₀ : Lin φ s a b] [l₁ : Le a 0] [l₂ : Le b 2097145]  :
    _root_.Cost.Ex E δ J v (@OptionT.run (Mid x.T) Dig (OptionT.mk (call (Keygen.Op.ids i j)))) (maybe (sized 514)) (opC 16 c) (n + b + 15 + φ.op) :=
  (exOp (z := .ids i j) 16 h rfl l₀ l₁ l₂ rfl nofun (trivial) rfl).mono (some_of fun y => fits _) le_rfl
instance opGuessKid  [h : Protocol.Field E v (i, d) s c n] [l₀ : Lin φ s a b] [l₁ : Le a 0] [l₂ : Le b 2097145]  :
    _root_.Cost.Ex E δ J v (@OptionT.run (Mid x.T) Unit (OptionT.mk (call (Keygen.Op.guessKid i d)))) (maybe (any)) (opC 18 c) (n + b + 15 + φ.op) :=
  (exOp (z := .guessKid i d) 18 h rfl l₀ l₁ l₂ rfl nofun (trivial) rfl).mono (some_of fun y => trivial) le_rfl
instance opTries  [h : Protocol.Field E v () s c n] [l₀ : Lin φ s a b] [l₁ : Le a 0] [l₂ : Le b 2097145]  :
    _root_.Cost.Ex E δ J v (@OptionT.run (Mid x.T) (Option (Fin 64)) (OptionT.mk (call (Keygen.Op.tries)))) (maybe (sized 10)) (opC 19 c) (n + b + 15 + φ.req) :=
  (exOp (z := .tries) 19 h rfl l₀ l₁ l₂ rfl nofun (trivial) rfl).mono (some_of fun y => fits _) le_rfl
instance opImage {r} {ims : List (Vec 6 Fq)} [h : Protocol.Field E v (d, ims) s c n] [l₀ : Lin φ s a b] [l₁ : Le a 0] [l₂ : Le b 2097145] [g' : Ev E v ims (many r k) c'' n''] [w : Le k 10] :
    _root_.Cost.Ex E δ J v (@OptionT.run (Mid x.T) (Dig × List Wide) (OptionT.mk (call (Keygen.Op.image d ims)))) (maybe (both (sized 514) (many (sized 38401) 10))) (opC 20 c) (n + b + 15 + φ.req) :=
  (exOp (z := .image d ims) 20 h rfl l₀ l₁ l₂ rfl nofun (g'.long.trans w.out) rfl).mono (some_if fun y e => ⟨fits _, many_snug (E := E) (e _ rfl)⟩) le_rfl
instance opGuessSi {y : Seed} [h : Protocol.Field E v y s c n] [l₀ : Lin φ s a b] [l₁ : Le a 0] [l₂ : Le b 2097145]  :
    _root_.Cost.Ex E δ J v (@OptionT.run (Mid x.T) Unit (OptionT.mk (call (Keygen.Op.guessSi y)))) (maybe (any)) (opC 21 c) (n + b + 15 + φ.op) :=
  (exOp (z := .guessSi y) 21 h rfl l₀ l₁ l₂ rfl nofun (trivial) rfl).mono (some_of fun y => trivial) le_rfl
instance opShowSi {y : Listing x.G} [h : Protocol.Field E v y s c n] [l₀ : Lin φ s a b] [l₁ : Le a 0] [l₂ : Le b 2097145]  :
    _root_.Cost.Ex E δ J v (@OptionT.run (Mid x.T) Seed (OptionT.mk (call (Keygen.Op.showSi y)))) (maybe (sized 386)) (opC 22 c) (n + b + 15 + φ.req) :=
  (exOp (z := .showSi y) 22 h rfl l₀ l₁ l₂ rfl nofun (trivial) rfl).mono (some_of fun y => fits _) le_rfl
instance opOpened {y : Party x.G → Seed} [h : Protocol.Field E v y s c n] [l₀ : Lin φ s a b] [l₁ : Le a 0] [l₂ : Le b 2097145]  :
    _root_.Cost.Ex E δ J v (@OptionT.run (Mid x.T) (PieceSet x.G → Vec 6 Fq) (OptionT.mk (call (Keygen.Op.opened y)))) (maybe (bySets six)) (opC 23 c) (n + b + 15 + φ.req) :=
  (exOp (z := .opened y) 23 h rfl l₀ l₁ l₂ rfl nofun (trivial) rfl).mono (some_of fun y => bySets_of_code fun _ => fits _) le_rfl
instance opLoad {P : PieceSet x.G → Pair} {ks : Party x.G → Key} [h : Protocol.Field E v (i, P, ks) s c n] [l₀ : Lin φ s a b] [l₁ : Le a 0] [l₂ : Le b 2097145] [g : Ev E v P (bySets (pairs k)) c' n'] [w : Le k 9] :
    _root_.Cost.Ex E δ J v (@OptionT.run (Mid x.T) Bool (OptionT.mk (call (Keygen.Op.load i P ks)))) (maybe (any)) (opC 24 c) (n + b + 15 + φ.req) :=
  (exOp (z := .load i P ks) 24 h rfl l₀ l₁ l₂ rfl nofun (fun C => let ⟨_, e⟩ := held_of g; let ⟨_, u⟩ := many_mem e _ (List.mem_map_of_mem (mem_sets C)); u.2.mono w.out) rfl).mono (some_of fun y => trivial) le_rfl
instance opClose {P : PieceSet x.G → Key} {ks : Party x.G → Key} [h : Protocol.Field E v (i, d, ks, P) s c n] [l₀ : Lin φ s a b] [l₁ : Le a 0] [l₂ : Le b 2097145]  :
    _root_.Cost.Ex E δ J v (@OptionT.run (Mid x.T) Box (OptionT.mk (call (Keygen.Op.close i d ks P)))) (maybe (both (sized 3842) (sized 514))) (opC 25 c) (n + b + 15 + φ.op) :=
  (exOp (z := .close i d ks P) 25 h rfl l₀ l₁ l₂ rfl nofun (trivial) rfl).mono (some_if fun y e => ⟨⟨rfl, (_root_.Cost.bytes_size y.1).trans_le (by have := e _ rfl; omega)⟩, fits _⟩) le_rfl
instance opName {y : Party x.G → Option (B 2592)} [h : Protocol.Field E v (d, y) s c n] [l₀ : Lin φ s a b] [l₁ : Le a 0] [l₂ : Le b 2097145]  :
    _root_.Cost.Ex E δ J v (@OptionT.run (Mid x.T) Unit (OptionT.mk (call (Keygen.Op.name d y)))) (maybe (any)) (opC 26 c) (n + b + 15 + φ.req) :=
  (exOp (z := .name d y) 26 h rfl l₀ l₁ l₂ rfl nofun (trivial) rfl).mono (some_of fun y => trivial) le_rfl
end

def routing (x : Caps) : Code := routeC (min x.G.width 15)
instance : Sized (routing x) 600 := ⟨size_route (min_le_right ..)⟩
instance exText [L : Lends E x φ] {i : Party x.G} {p : Y x.T α} {T} [h : _root_.Cost.Ex E δ (textPort θ φ) v p.run T c n] [hi : Ev E v i (sized a) c' n']
    [hm : Ev E v m (sized a') c'' n''] [Le a' 301] : _root_.Cost.Ex E δ J v (text i m p).run T (viaCode c (.pair c' c'') (routing x)) (n + (n' + n'' + 1) + 6) :=
  Ex.via (H := Via.of (hi.two hm) fun _ ⟨_, _, e, g, g'⟩ => by
    rw [e, g.1, g'.1, routing, min_eq_left (width_15 L.row)]; exact vias_route L.row i (cnt_lt hm)) (h := h)
abbrev quitC : Code := .comp (.num 0) (opC 28 (.num 0))
instance exQuit : _root_.Cost.Ex E δ J v (quit : W x.T α).run (maybe never) quitC (20 + φ.op) :=
  have h := exOp (E := E) (δ := δ) (v := v) (z := (.quit : Keygen.Op x.T)) (y := ()) (f := false) 28 ⟨inferInstance⟩ rfl (⟨by omega⟩ : Lin φ 1 0 1) ⟨le_rfl⟩
    ⟨by norm_num⟩ rfl nofun trivial rfl
  ⟨h.out.bind fun _ _ _ g => .ret ⟨rfl, by have := g.2; simp only [Bool.false_eq_true, if_false, Nat.size_zero] at *; omega⟩⟩
include U in
theorem keepThen {P : Prop} {p : W x.T β} {r : _root_.Cost.Rep β} (h : Ev E v P (sized b) c m) (h' : P → _root_.Cost.Ex E δ J v p.run (maybe r) c' n) :
    _root_.Cost.Ex E δ J v (Keygen.keep P >>= fun _ => p).run (maybe r) (.ite c c' quitC) (m + max n (20 + φ.op) + 1) := by
  refine ⟨Sim.test h (fun j hj g => ?_) fun j hj g => ?_⟩
  · unfold Keygen.keep; rw [if_pos g]; exact (h' g).out.mono fun _ _ _ u => ⟨u.1, by have := u.2; simp only; omega⟩
  · unfold Keygen.keep; rw [if_neg g]
    exact (exQuit (J := J) (α := β)).out.mono fun _ _ _ u => ⟨maybe_mono (fun _ _ e => e.elim) _ _ u.1, by have := u.2; simp only; omega⟩
instance (priority := 1100) exStop {p : W x.T α} {S} [h : _root_.Cost.Ex E δ J v p.run S c n] :
    _root_.Cost.Ex E δ J v (p >>= fun _ => (failure : W x.T β)).run (maybe never) (.comp (.num 0) c) (n + 2) :=
  ⟨h.out.bind fun o _ _ g => by cases o <;> exact .ret ⟨rfl, by have := g.2; simp only [Nat.size_zero]; omega⟩⟩

variable [L : Lends E x φ]
include L in
theorem ev_party (i : Party x.G) : Ev E v i (sized 4) (cst 3 i.val) 4 :=
  (ev_cst (b := 3) (N := 7) (by have := i.2.trans_le (rows_of L.row).2.2.1; omega) (by decide)).as fun _ g => ⟨g.1, g.1 ▸ Snug.out (E := E) i⟩
instance evH : Ev E v x.G.W.h (sized (α := Party x.G) 4) (cst 3 x.G.W.h.val) 4 := ev_party _
instance evLd : Ev E v x.dl (sized (α := Party x.G) 4) (cst 3 x.dl.val) 4 := ev_party _
instance evPart : Ev E v x.U (sized (α := PieceSet x.G) 6) (Protocol.fixed (α := PieceSet x.G) x.U 6) 6 :=
  ev_fixed (Snug.out (E := E) (α := PieceSet x.G) _) ⟨rfl, Snug.out (E := E) (α := PieceSet x.G) _⟩
omit L in
theorem ev_cap (h : n < 2 ^ 256) : Ev E v n (sized 257) (cst 256 n) 257 :=
  (ev_cst (N := n) le_rfl h).as fun _ g => ⟨g.1, g.1 ▸ Nat.succ_le_succ (Nat.size_le.2 h)⟩
instance evNi : Ev E v x.G.W.qRun (sized 257) (cst 256 x.G.W.qRun) 257 := ev_cap (by have := L.caps; change x.W.qRun < _; omega)
instance evR : Ev E v x.G.W.qG (sized 257) (cst 256 x.G.W.qG) 257 := ev_cap (by have := L.caps; change x.W.qG < _; omega)
end Rime.Counted.Upper
