import Sponge.Lump
import Sponge.LowPermA
import Small.Top
import Small.WalkFn
import Sponge.RealB
/-! The code of Keccak-f in the place of the permutation. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir Kp
open Sponge (keccakF)
attribute [local irreducible] fuel

/-- What the code of keccak_f at k reveals, from the words l = ip, return address, fp, sp, io and the address of the state. -/
def Data.keccak (D : Data) (S : Source) (k : Nat) (l : List Nat) : List (List Nat) :=
  let base := l.getD 0 0 - k
  let T := (fnFlow (D.cfg fun _ => none) keccak_f ⟨base, l.getD 4 0, l.getD 2 0, [l.getD 5 0], [], fun _ => true⟩ 0 fun _ => .done).comp
    (leaks D.T base (fun f => (D.hfn S f).bind (D.frag f)) (fun _ _ _ _ _ => pure ()) (((D.tbl kf).elim 0 (·.deep)) + 1) kf .done
      (l.getD 2 0) (l.getD 3 0) (l.getD 1 0) fun _ => .done)
  words (T.feed (keccakLeaks ++ [.leak []])).1
/-- The steps of the real code c, with a call of keccak_f as one step that has the events of the hook. -/
def lumpK (c : Call) (O : Oracle) (G : List Nat → List (List Nat)) : Next := fun s n l s' =>
  sure c O s n l s' ∨ ∃ w, l = [.leak [], .leak w] ∧ Steps (sure c O) n s ((G w).map .leak) s'

variable {D : Data} {vec : Proc → Option (Fn × (Dyn → Processor.K Unit))} {S : Source} {k : Nat}
  {c : Call} {s0 : State} {ins : List Bytes}
theorem keccak_runs (hS : S.Ok) (h : D.Ok vec S) (hp : S.H.lookup kf = some keccak_f) (hR : c.Ready s0 ins) (hT : c.T = D.T)
    (hI : c.I = D.image) (O : Oracle) (F : Next) {i : Info} (hi : D.tbl kf = some i) (ia : i.at_ = k) :
    Permuting keccakF c (lumpK { c with ideal := false } O (D.keccak S k)) F s0.mem i := by
  intro E dep io a fp s t b s' hv hr sp ra up m en _
  obtain ⟨rfl, rfl, g, p1, p2, p3⟩ := permFn_run hv hr
  have ni : inline keccak_f.head keccak_f.body = false := by decide +kernel
  have e0 : D.hfn S kf = fnOf (D.cfg fun _ => none) keccak_f := by simp [Data.hfn, Data.proc, hp, ni]
  obtain ⟨q, hq⟩ : ∃ q, D.hfn S kf = some q := by
    have k := h.hfns _ (lookup_mem hp)
    cases e : D.hfn S kf with
    | some q => exact ⟨q, rfl⟩
    | none => simp [Data.hfnOk, e, hp, ni] at k
  obtain ⟨_, i', -, k1, rk, -⟩ := hfn_ok h hq
  rw [hi] at k1; cases k1
  obtain ⟨l0, u, s2, r1, r0, r2, r3, r5, r6⟩ := keccak_ir hS h hR hI O hp (e0 ▸ hq) rk en g
  have lt : io % 2 ^ 64 = io := by
    have := en.args
    simp only [List.length_cons, List.length_nil, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
      List.cons.injEq] at this
    rw [this.1]; exact Nat.mod_eq_of_lt load_lt
  let c' : Call := { c with ideal := false }
  have hR' : c'.Ready s0 ins := ⟨hR.1, hR.2, hR.3, hR.4, hR.5, hR.6, hR.7, hR.8, hR.9, hR.10⟩
  obtain ⟨n, u', m', a1, a2, a3⟩ := walks c' (sure c' O) F O (D.hcallee S) D.tbl (fun f => (D.hfn S f).bind (D.frag f)) (fun _ _ _ _ _ => pure ())
    s0 ins hR' (hI ▸ unpack_lt _) (Two.ok (hT ▸ h.two)) (covers_sure hR')
    (fun f q e => by
      obtain ⟨q', e', e''⟩ := Option.map_eq_some_iff.1 e
      cases e''
      obtain ⟨g, i, k1, k2, -, k3⟩ := hfn_ok h e'
      exact ⟨i, g, k2, by simp only [e', Option.bind_some, k1], hT ▸ hI ▸ k3, nofun⟩)
    (fun f k e => by obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 e; cases e)
    (fun f d k e => by obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 e; cases e)
    (i.deep + 1) kf q i [io, a] fp { s with var := Ir.bind q.ps [io, a] } u false s2 (by simp only [Data.hcallee, hq, Option.map_some]) hi
    l0.symm rfl r1 sp ra 0 m ⟨en.1, en.2, en.3, en.4, en.5, en.6, en.7, en.8, en.9, en.10, en.11, en.12⟩ nofun
  simp only [Bool.false_and, Bool.false_eq_true, if_false] at a3
  obtain ⟨c1, c2, c3⟩ := a3
  have st := a2.steps
  have sp' : (D.keccak S k [c.P.code + i.at_, ra, fp, sp, io, a]).map .leak = u' := by
    rw [← steps_leaks st rfl (((c3 .done fun _ => .get fun _ => .done).marks).trans r2)]
    have t := (r3.comp (c3 .done fun _ => .done)).last
    simp only [Data.keccak, hi, ia, Option.elim, List.getD_cons_zero, List.getD_cons_succ, Nat.add_sub_cancel, ← hT]
    rw [← t]
  refine ⟨n, _, m', a1, .inl ((Steps.step (.inr ⟨_, rfl, sp' ▸ st⟩) (.refl _)).cast rfl (List.append_nil _)), ?_⟩
  simp only [Bool.false_and, Bool.false_eq_true, if_false]
  refine ⟨⟨c1.ip, c1.regs, ⟨p2.trans (en.agree.1.trans c1.size.symm), p1.trans (r5.symm.trans c1.agree.2.1),
    fun x hx => ((congrArg (· % 256) (p3 x)).trans (r6 x hx)).trans (c1.agree.2.2 x hx)⟩, c1.size, c1.frame⟩,
    fun _ => ⟨(c2 trivial).1, fun x hx hr => ?_⟩, fun ex κ => ?_⟩
  · cases hx
    exact ((c2 trivial).2 _ rfl hr).trans r0
  · rw [lt]
    exact fun rest => (Turns.put [] (Turns.put_one [c.P.code + i.at_, ra, fp, sp, io, a] (κ ()))) rest

theorem fill_leak (G) (x : Nat) (w : List Nat) (t : Events) : fill G (.leak (x :: w) :: t) = .leak (x :: w) :: fill G t := by
  rw [fill]; nofun
theorem fill_mark (G) {e : Ev Store} (h : e.isLeak = false) (t : Events) : fill G (e :: t) = e :: fill G t := by
  rw [fill]; rintro _ _ rfl; cases h
theorem out_head {j : Nat} {s s' : State} {l : Events} (e : c.out j s = some (l, s')) :
    ∃ w, l = [.leak (s.ip :: w)] ∨ ∃ y, y.isLeak = false ∧ l = [.leak (s.ip :: w), y] := by
  simp only [Call.out, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨_, -, a, -, t, -, ⟨u, v⟩, -, e⟩ := e
  split at e
  · rw [← (both e).1]; exact ⟨_, .inr ⟨_, rfl, rfl⟩⟩
  obtain ⟨b, -, e⟩ := Option.bind_eq_some_iff.1 e
  split at e <;> rw [← (both e).1]
  · exact ⟨_, .inr ⟨_, rfl, rfl⟩⟩
  · split
    · exact ⟨_, .inr ⟨_, rfl, rfl⟩⟩
    · exact ⟨_, .inl rfl⟩
theorem next_head {O : Oracle} (hi : c.ideal = false) {s s' : State} {l : Events} (e : c.next O s = some (l, s')) :
    ∃ w, l = [.leak (s.ip :: w)] ∨ ∃ y, y.isLeak = false ∧ l = [.leak (s.ip :: w), y] := by
  have st : c.step s = some (l, s') → ∃ w, l = [.leak (s.ip :: w)] ∨ ∃ y, y.isLeak = false ∧ l = [.leak (s.ip :: w), y] := fun e => by
    simp only [Call.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨_, -, _, -, ⟨_, _⟩, -, _, -, e⟩ := e
    rw [← (both e).1]; exact ⟨_, .inl rfl⟩
  unfold Call.next at e
  split at e
  · exact out_head e
  · rw [if_neg (by simp [hi])] at e; exact st e
  · exact st e

theorem runOn_ideal (c : Call) (b : Bool) (π) : ∀ n s, Call.runOn { c with ideal := b } k π n s = c.runOn k π n s
  | 0, _ => rfl
  | n + 1, s => by
    have ih : Call.runOn { c with ideal := b } k π n = c.runOn k π n := funext (runOn_ideal c b π n)
    rw [Call.runOn, Call.runOn, ih]; rfl
theorem drives_real (hS : S.Ok) (h : D.Ok vec S) (hp : S.H.lookup kf = some keccak_f) (hk : ∀ i, D.tbl kf = some i → i.at_ = k)
    (hR : c.Ready s0 ins) (hT : c.T = D.T) (hI : c.I = D.image) (O : Oracle) : Drives keccakF c k D.tbl s0.mem
      (lumpK { c with ideal := false } O (D.keccak S k)) (Call.runs { c with ideal := false } O) (fill (D.keccak S k)) := by
  let c' : Call := { c with ideal := false }
  have hR' : c'.Ready s0 ins := ⟨hR.1, hR.2, hR.3, hR.4, hR.5, hR.6, hR.7, hR.8, hR.9, hR.10⟩
  refine ⟨fun s pc l s' a b _ d => .inl (covers_sure hR' s pc l s' a b nofun d),
    fun s j l s' a b d f => .inl ((calls_of (c := c') (O := O) hR' (fun _ _ _ h => h) fun _ => []).out s j l s' a b d f),
    fun F i hi => keccak_runs hS h hp hR hT hI O F hi (hk i hi), fun s n l s' h => ?_, fun s n l s' j t h r => ?_, fun s x j a b => ?_⟩
  · rcases h with h | ⟨w, rfl, -⟩
    · obtain ⟨w, rfl | ⟨y, hy, rfl⟩⟩ := next_head rfl h.2.2.1
      · exact fun _ _ _ m => by simp at m
      · exact fun _ _ _ m => by
          simp only [List.mem_cons, reduceCtorEq, false_or, List.not_mem_nil, or_false] at m
          subst m; cases hy
    · exact fun _ _ _ m => by simp at m
  · rcases h with h | ⟨w, rfl, h⟩
    · have z := runs_steps (Steps.step h (.refl _)) j
      rw [Nat.add_zero, List.append_nil, r] at z
      rw [z]
      obtain ⟨w, rfl | ⟨y, hy, rfl⟩⟩ := next_head rfl h.2.2.1
      · exact (fill_leak ..).symm
      · simp only [List.cons_append, List.nil_append, fill_leak, fill_mark _ hy]
    · rw [runs_steps h, r]; rfl
  · rw [runs_succ, if_pos (show s.ip = c'.P.back from a)]
    exact (show c'.last s = _ from b).trans (by rw [fill]; rfl; nofun)
end Small
