import Cost.Proof.EachMore
import Rime.Counted.Proof.Protocol.Rec
open Cost
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
namespace Rime.Counted.Protocol
open Classical Finset Common Cost.Val
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog)
open Cost.Data (code)
open Cost.Met (bytes_size list_size fun_size fq_size mat_size vec_size)
open scoped ENNReal
variable {α β : Type} {x : Caps} {E : Library} {δ : ℝ≥0∞} {v : Val} {c c' : Code} {a a' b b' e e' k m m' n s N : ℕ}
variable {Q σ : Type} {R : Q → Type} {J : Port Q R} {r : _root_.Cost.Rep α} {r' : _root_.Cost.Rep β} {c'' : Code} {n' m'' : ℕ}

theorem fold_none (g : σ → α → OptionT (Prog Q R) σ) : ∀ l : List α,
    l.foldlM (fun o y => o.elim (pure none) fun s => (g s y).run) none = (pure none : Prog Q R (Option σ))
  | [] => rfl | _ :: l => fold_none g l
theorem fold_run (g : σ → α → OptionT (Prog Q R) σ) : ∀ (l : List α) (s : σ),
    (l.foldlM g s).run = l.foldlM (fun o y => o.elim (pure none) fun s => (g s y).run) (some s)
  | [], _ => rfl
  | y :: l, s => by
    rw [List.foldlM_cons, List.foldlM_cons]
    refine congrArg (Prog.bind _) (funext fun o => ?_)
    cases o with
    | none => exact (fold_none g l).symm
    | some s => exact fold_run g l s
abbrev goOn (c : Code) : Code := orElse (.comp .snd .fst)
  (.comp c (.pair (.pair (.comp .fst (.comp .fst .fst)) .snd) (.comp .snd .fst))) (.num 0)
theorem optFold {g : σ → α → OptionT (Prog Q R) σ} {s₀ : σ} {l : List α} (I : ℕ → _root_.Cost.Rep σ) (h : Ev E v l (many r k) c m)
    (h' : Ev E v s₀ (I l.length) c' m') (step : ∀ i < l.length, ∀ (y : _root_.Cost.Held (I (i + 1))) (z : _root_.Cost.Held r),
      _root_.Cost.Ex E δ J (pair (pair v y.w) z.w) (g y.a z.a).run (maybe (I i)) c'' m'') :
    _root_.Cost.Ex E δ J v (l.foldlM g s₀).run (maybe (I 0)) (foldCode c (.pair (.num 1) c') (goOn c'')) (m + m' + k * (m'' + k.size + 50) + 19) := by
  rw [fold_run]
  refine (Ex.fold (fun i => maybe (I i)) h (inferInstance : Ev E v (some s₀) _ _ _) (n'' := m'' + 27) fun i hi y z => ?_).mono
    (fun _ _ => id) (by nlinarith)
  exact (Ex.caseOption (fun o => o.elim (pure none) fun s => (g s z.a).run) ⟨_, 3, rfl, y.ok, le_rfl⟩ (n' := 1) ⟨.ret ⟨rfl, le_rfl⟩⟩
    fun s => (step i hi s z).after (k := 11) rfl).mono (fun _ _ => id) (by omega)
instance optMap {p : OptionT (Prog Q R) α} {f : α → β} {T} [h : _root_.Cost.Ex E δ J v (p >>= fun y => pure (f y)).run T c n] :
    _root_.Cost.Ex E δ J v (f <$> p).run T c n := by rwa [bind_pure_comp] at h
abbrev mapCode (c c' : Code) : Code := orFail (foldCode c (.pair (.num 1) (.num 0)) (goOn (orFail (.comp c' (.pair (.comp .fst .fst) .snd))
  (.pair (.num 1) (.pair .snd (.comp .snd (.comp .fst .fst)))))))
  (.pair (.num 1) (walk .snd (.num 0) (.pair .snd (.comp .snd .fst))))
theorem optMapM' {f : α → OptionT (Prog Q R) β} {l : List α} (h : Ev E v l (many r k) c m)
    (h' : ∀ z : _root_.Cost.Held r, _root_.Cost.Ex E δ J (pair v z.w) (f z.a).run (maybe r') c' m') :
    _root_.Cost.Ex E δ J v (l.mapM f).run (maybe (many r' k)) (mapCode c c') (m + k * (m' + 2 * k.size + 105) + 52) := by
  rw [List.mapM_eq_reverse_foldlM_cons, ← bind_pure_comp]
  have a := optFold (δ := δ) (J := J) (g := fun acc y => (· :: acc) <$> f y) (fun i => many r' (l.length - i)) h
    (c' := .num 0) (m' := 1) ⟨_, _, rfl, many_nil.2 rfl, le_rfl⟩ (m'' := m' + 5 + 1 + 10 + 11) fun i hi y z => optMap (h := Ex.optBind (r' := many r' (l.length - i))
      (h := (h' z).after (k := 5) (c' := .pair (.comp .fst .fst) .snd) rfl) (f := fun _ => maybe (many r' (l.length - i)))
      (c' := .pair (.num 1) (.pair .snd (.comp .snd (.comp .fst .fst)))) (n' := 10)
      (h' := fun u => Ex.optPure (h := Ex.pure (h := ⟨_, _, rfl, ⟨rfl, many_step u.ok y.ok hi⟩, le_rfl⟩))))
  refine (Ex.optBind (r := many r' k) (h := a.mono (maybe_mono fun _ _ u => u.le (u.1.trans h.long)) le_rfl)
    (f := fun _ => maybe (many r' k)) (h' := fun z => inferInstance)).mono (fun _ _ => id) (by nlinarith)
instance optMapM {f : α → OptionT (Prog Q R) β} {l : List α} {s : _root_.Cost.Held r → _root_.Cost.Rep (Option β)} {T} [h : Ev E v l (many r k) c m]
    [h' : ∀ z : _root_.Cost.Held r, _root_.Cost.Ex E δ J (pair v z.w) (f z.a).run (s z) c' m'] [e : Const s T] [i : AsMaybe T r'] :
    _root_.Cost.Ex E δ J v (l.mapM f).run (maybe (many r' k)) (mapCode c c') (m + k * (m' + 2 * k.size + 105) + 52) := by
  obtain rfl := e.out; exact optMapM' h fun z => (h' z).mono i.out le_rfl
theorem forM_fold (f : α → OptionT (Prog Q R) Unit) : ∀ l : List α, l.forM f = l.foldlM (fun _ y => f y) ()
  | [] => rfl | y :: l => by rw [List.foldlM_cons]; exact congrArg (f y >>= ·) (funext fun _ => forM_fold f l)
instance optForM {f : α → OptionT (Prog Q R) Unit} {l : List α} {s : _root_.Cost.Held r → _root_.Cost.Rep (Option Unit)} {T r₁} [h : Ev E v l (many r k) c m]
    [h' : ∀ z : _root_.Cost.Held r, _root_.Cost.Ex E δ J (pair v z.w) (f z.a).run (s z) c' m'] [e : Const s T] [i : AsMaybe T r₁] :
    _root_.Cost.Ex E δ J v (l.forM f).run (maybe any) (foldCode c (.pair (.num 1) (.num 0)) (goOn (.comp c' (.pair (.comp .fst .fst) .snd))))
                  (m + k * (m' + k.size + 56) + 20) := by
  obtain rfl := e.out
  rw [forM_fold]
  exact (optFold (fun _ => any) h (m' := 1) ⟨_, _, rfl, trivial, le_rfl⟩ fun _ _ _ z => ((h' z).after (k := 5) rfl).mono
    (fun _ _ u => maybe_mono (fun _ _ _ => trivial) _ _ (i.out _ _ u)) le_rfl).mono (fun _ _ => id) (by nlinarith)
instance optDiscard {p : OptionT (Prog Q R) α} {T} [h : _root_.Cost.Ex E δ J v p.run T c n] [i : AsMaybe T r] :
    _root_.Cost.Ex E δ J v (discard p).run (maybe any) c n := ⟨by
  rw [discard, Functor.mapConst, ← Sim.bind_ret (run E c v)]
  exact h.out.bind fun o y g ⟨u, u'⟩ => by
    have := i.out _ _ u
    cases o with
    | none => exact .ret ⟨this, u'⟩
    | some _ => exact .ret ⟨⟨this.1, trivial⟩, u'⟩⟩

variable {G : Setting} {T : Signer G} {J : Port (Ora T) Ora.Ans}
theorem exThen {P : Prop} {p : Y T β} (h : Ev E v P (sized b) c m) (h' : P → _root_.Cost.Ex E δ J v p.run (maybe r') c' m') :
    _root_.Cost.Ex E δ J v (test P >>= fun _ => p).run (maybe r') (.ite c c' (.num 0)) (m + m' + 2) := by
  refine ⟨Sim.test h (fun j hj g => ?_) fun j hj g => ?_⟩
  · rw [test, if_pos g]; exact (h' g).out.mono fun _ _ _ u => ⟨u.1, by have := u.2; simp only; omega⟩
  · rw [test, if_neg g]; exact .ret ⟨rfl, by simp only [Nat.size_zero]; omega⟩
instance (priority := 1100) exTestThen {P : Prop} {p : Y T β} {S} [h : Ev E v P (sized b) c m] [h' : _root_.Cost.Ex E δ J v p.run S c' m'] [i : AsMaybe S r'] :
    _root_.Cost.Ex E δ J v (test P >>= fun _ => p).run (maybe r') (.ite c c' (.num 0)) (m + m' + 2) := exThen h fun _ => h'.mono i.out le_rfl
instance exTest {P : Prop} [h : Ev E v P (sized b) c m] :
    _root_.Cost.Ex E δ J v (test (T := T) P).run (maybe any) (.ite c (.pair (.num 1) (.num 0)) (.num 0)) (m + 6) := by
  rw [← bind_pure (test P)]
  exact exThen h (m' := 4) (p := pure ()) fun _ => Ex.optPure (h := Ex.pure (h := ⟨_, _, rfl, ⟨rfl, trivial⟩, le_rfl⟩))
instance exNeed {o : Option α} {S} [h : Ev E v o S c m] : _root_.Cost.Ex E δ J v (need (T := T) o).run S c m := Ex.pure
instance exAll {l : List α} {f : α → Y T Unit} {S} [h : _root_.Cost.Ex E δ J v (l.forM f).run S c m] : _root_.Cost.Ex E δ J v (all l f).run S c m := h

class Short (s : String) : Prop where out : (context s).length ≤ 19
instance : Short "round" := ⟨by decide⟩
instance : Short "certify" := ⟨by decide⟩
instance : Short "ack" := ⟨by decide⟩
instance evContext {t : String} [h : Short t] : Ev E v (context t) (sized 154) (fixed (context t) 154) 154 :=
  have : (code (context t)).size ≤ 154 := by have := h.out; rw [_root_.Cost.bytes_size]; omega
  ev_fixed this ⟨rfl, this⟩
instance evVerify {vk t y} {z : Shake.Mark Bytes} [h : Ev E v (z.1.1 = (t, y)) (sized a) c m] :
    Ev E v (x.G.W.identity.verify vk t y z = true) (sized 2) c m := h.test (by simp)
theorem hostSign_eq (seed : Key) (t : String) (d : Dig) (rnd : Key) : identitySign (T := x.T) seed t d rnd =
    H (.identity seed) >>= fun _ => pure ((((context t, d.bytes), rnd), none) : Shake.Mark Bytes) := by
  refine congrArg (H (.identity seed) >>= ·) (funext fun xi => ?_)
  change test (decide _ = true) >>= _ = _
  rw [test, if_pos (by simp)]; rfl
instance mkMark {t : String} {d : Dig} {rnd : Key} [u : Short t] [h : Ev E v ((context t, d.bytes), rnd) (sized a) c m] :
    Ev E v ((((context t, d.bytes), rnd), none) : Shake.Mark Bytes) mark (.pair c (.num 0)) (m + 2) :=
  (h.two (evAbsent (α := Bytes))).as fun _ ⟨_, _, e, g, g'⟩ => ⟨by rw [e, g.1, g'.1]; rfl, by have := u.out; simp [B.bytes]; omega, rfl⟩
instance exHostSign {seed : Key} {t : String} {d : Dig} {rnd : Key} {J : Port (Ora x.T) Ora.Ans}
    [h : _root_.Cost.Ex E δ J v (@OptionT.run (X x.T) (Shake.Mark Bytes) (H (.identity seed) >>= fun _ => pure (((context t, d.bytes), rnd), none)))
      (maybe mark) c m] : _root_.Cost.Ex E δ J v (@OptionT.run (X x.T) (Shake.Mark Bytes) (identitySign seed t d rnd)) (maybe mark) c m := by
  rwa [hostSign_eq]

section
variable {J : Port (Ora x.T) Ora.Ans} {K : Key} {V d : Dig} {i j : Party x.G}
instance exPayload {S} [h : _root_.Cost.Ex E δ J v (@OptionT.run (X x.T) (List Key) ((sent i j).mapM fun C => H (.dealDraw d (.seed C)))) S c m] :
    _root_.Cost.Ex E δ J v (dealSeeds d i j).run S c m := h
instance exView {es : Party x.G → Entry x.G} {S} [h : _root_.Cost.Ex E δ J v (@OptionT.run (X x.T) Dig
    (((parties x.G).mapM fun j => (H (.entry (es j)) : Y x.T Dig)) >>= fun l => H (.view V k l []))) S c m] :
    _root_.Cost.Ex E δ J v (view V k es).run S c m := h
def idOf (x : Caps) (K : Key) (k : ℕ) (y : Dig) : Dig := x.W₀.prf.use K (.id k y)
instance evIdOf {y : Dig} {r} [h : Ev E v (x.W₀.prf.use K (.id k y)) r c m] [t : _root_.Cost.Sub r exact] : Ev E v (idOf x K k y) (sized 514) c m :=
  h.as fun _ u => t.out _ _ u ▸ fits (idOf x K k y)
instance exKeyId {S} [h : _root_.Cost.Ex E δ J v (@OptionT.run (X x.T) Dig
    ((H (.id d) : Y x.T Dig) >>= fun y => pure (idOf x K (256 * pairNumber i j) y))) S c m] : _root_.Cost.Ex E δ J v (keyId K d i j).run S c m := h
instance exRound {y : SecondEntry x.G} {S} [h : _root_.Cost.Ex E δ J v (@OptionT.run (X x.T) Dig
    ((H (.entry (.two y)) : Y x.T Dig) >>= fun e => H (.round V 2 (number j) e))) S c m] :
    _root_.Cost.Ex E δ J v (Shake.roundDigest V j y).run S c m := h
instance exNamed {p : Description x.G} {P : Public x.G} {S} [h : _root_.Cost.Ex E δ J v (@OptionT.run (X x.T) Dig
    ((H (.description p) : Y x.T Dig) >>= fun pid => (H (.publicValues P) : Y x.T Dig) >>= fun e => H (.group pid V e))) S c m] :
    _root_.Cost.Ex E δ J v (Shake.named p V P).run S c m := h
instance exUnbox {y : Box} {S} [h : _root_.Cost.Ex E δ J v (@OptionT.run (X x.T) Bytes
    ((H (.box K y.2) : Y x.T (B (32 * x.G.width))) >>= fun pad => (pure (xorBytes y.1 pad.bytes) : Y x.T Bytes) >>= fun secret =>
      (H (.mac K d k secret) : Y x.T Dig) >>= fun t => test (t = y.2) >>= fun _ => pure secret)) S c m] :
    _root_.Cost.Ex E δ J v (unbox K d k y).run S c m := h
end
end Rime.Counted.Protocol
