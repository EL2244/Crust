import Sponge.PermDef
import Small.TopMain
import Small.WalkFn
/-! Functions with one more hook. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
/-- As Walks, where a function may also be carried out by N in a way of its own. -/
theorem walksOn (c : Call) (N F : Next) (O : Oracle) (P tbl G S) (s0 ins) (hR : c.Ready s0 ins) (hb : ∀ b ∈ c.I.bytes, b < 256) (hT : c.T.Ok)
    (hN : Covers c N)
    (hP : ∀ f q, P f = some (.proc q) → (∃ i g, tbl f = some i ∧ G f = some g ∧ Checked c.T c.I tbl i q g ∧
      (c.ideal = true → c.I.hooks.lookup i.at_ = none)) ∨ G f = none ∧ ∀ i ∈ tbl f, ∀ d vs fp s t b s', vs.length = q.ps.length →
        s.var = Ir.bind q.ps vs → run (c.env O P) d q fp s = some (t, b, s') → Runs c N F s0.mem i (S f) false vs fp s t b (some (q.res.val s')) s')
    (hO : ∀ f k, P f = some (.out k) → G f = none ∧ ∀ i ∈ tbl f, ∀ vs fp s r, out (c.env O P) k vs s = some r →
      Runs c N F s0.mem i (S f) true vs fp s r.1 r.2.1 none r.2.2)
    (hH : ∀ f d k, P f = some (.hook d k) → G f = none ∧ ∀ i ∈ tbl f, ∀ vs fp s r, hook (c.env O P) d k vs s = some r →
      Runs c N F s0.mem i (S f) true vs fp s r.1 r.2.1 none r.2.2) :
    ∀ d f q i vs fp s t b s', P f = some (.proc q) → tbl f = some i → vs.length = q.ps.length → s.var = Ir.bind q.ps vs →
      run (c.env O P) d q fp s = some (t, b, s') →
      Runs c N F s0.mem i (leaks c.T c.P.code G S d f) false vs fp s t b (some (q.res.val s')) s' := by
  have lk : ∀ d f, G f = none → leaks c.T c.P.code G S d f = S f := fun d f e => by
    cases d with
    | zero => rfl
    | succ d => funext ex fp sp ra; simp only [leaks, e]
  intro d
  induction d with
  | zero => exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ e => nomatch e
  | succ d ih =>
    intro f q i vs fp s t b s' pf ti hl hv r
    rcases hP f q pf with ⟨i', g, a1, a2, ⟨count, len, H, a3, a4, a5⟩, a6⟩ | ⟨a1, a2⟩
    case inr => rw [lk _ f a1]; exact a2 i ti _ vs fp s t b s' hl hv r
    intro sp ra up m en _
    cases ti.symm.trans a1
    obtain ⟨n, u, m', b1, b2, b3, b4, b5⟩ := fn_sound (x := ⟨c, N, F, s0.mem, q.gap, q.frame, maskOf c.T, i, fp, sp, ra, s, m, leaks c.T c.P.code G S d⟩)
      (y := ⟨O, P, tbl, run (c.env O P) d⟩) hR.lay hN hT
      ⟨fun f q i a b vs fp s t z s' e1 e2 e3 => ih f q i vs fp s t z s' a b e1 e2 e3,
        fun f k i a b vs fp s r e => by have := (hO f k a).2 i b vs fp s r e; rwa [← lk d f (hO f k a).1] at this,
        fun f e k i a b vs fp s r g => by have := (hH f e k a).2 i b vs fp s r g; rwa [← lk d f (hH f e k a).1] at this⟩
      rfl rfl rfl a3 (fun j => chain_decodes hR.image.1 hb hT count a4 a5 a6 (j.imp id fun j => by have := hR.image.2; omega)) en hl hv r
    refine ⟨n, u, m', b1, b2, ?_⟩
    simp only [Bool.and_false, Bool.false_eq_true, if_false]
    exact ⟨b3, fun e => ⟨(b4 e).1, fun v hv _ => by cases hv; exact (b4 e).2⟩, fun ex k => by simp only [leaks, a2]; exact b5 k⟩

variable {D : Data} {S : Source} {k : Nat}
/-- I has the bytes of the binary, and hooks of the binary or at k. -/
def Near (D : Data) (k : Nat) (I : Image) : Prop := I.bytes = D.image.bytes ∧ ∀ h ∈ I.hooks, h ∈ D.image.hooks ∨ h.1 = k
theorem near_on : Near D k (D.imageOn k) := ⟨rfl, fun _ hh => (List.mem_append.1 hh).imp id fun e => by rw [List.mem_singleton.1 e]⟩
theorem near_at : Near D k (D.imageAt k) := ⟨rfl, fun _ hh => .inr (by rw [List.mem_singleton.1 hh])⟩
theorem Near.lookup {I : Image} (h : Near D k I) {a : Nat} (h1 : D.image.hooks.lookup a = none) (h2 : a ≠ k) : I.hooks.lookup a = none :=
  List.lookup_eq_none_iff.2 fun p hp => (h.2 p hp).elim (List.lookup_eq_none_iff.1 h1 p) fun e => by rw [e]; simpa using h2
theorem code_near (hK : D.PermOk S k) {I : Image} (hI : Near D k I) {α : Type} {j : Nat} {f : Nat → Nat → Nat → Option α} {x : α}
    (h : D.code j f = some x) : ∃ n v, f (D.off j) n v = some x ∧ window I (D.off j) n = v ∧ D.off j + n ≤ I.bytes.length ∧
      (D.T.pushes = true ∨ D.off j % 4 = 0) ∧ ∀ h ∈ I.hooks, h.1 ≤ D.off j ∨ D.off j + n ≤ h.1 + D.T.span := by
  unfold Data.code at h
  split at h
  case h_2 => cases h
  rename_i n v e
  rw [force_eq] at h
  split at h
  case isFalse => cases h
  rename_i g
  obtain ⟨a, b⟩ := window_part e g.1
  refine ⟨n, v, h, by rw [← a, window, window, hI.1], hI.1 ▸ b, g.2.1, fun y hy => (hI.2 y hy).elim
    (fun hy => by simpa using List.all_eq_true.1 g.2.2 y hy) fun e' => e' ▸ hK.parts j n v e⟩
theorem checked_near (hK : D.PermOk S k) {I : Image} (hI : Near D k I) {f : Nat} {q : Fn} {g : Frag} (h : D.frag f q = some g) :
    ∃ i, D.tbl f = some i ∧ ranked D.tbl i q = true ∧ Checked D.T I D.tbl i q g := by
  simp only [Data.frag, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨i, e, u, -, h⟩ := h
  obtain ⟨n, v, h, a, b, -, d⟩ := code_near hK hI h
  split at h
  case isFalse => cases h
  rename_i k
  rw [k.1] at a b d
  exact ⟨i, e, k.2, u.count, n, u.hints, a ▸ h, b, d⟩
theorem chain_near (hK : D.PermOk S k) {c : Call} {s0 : State} {ins} (hR : c.Ready s0 ins) (hT : c.T = D.T) (hI : Near D k c.I) (h2 : Two D.T)
    {j count a : Nat} {L : Ops} (h : D.ops j count = some (a, L)) (hh : D.image.hooks.lookup a = none) (hk : a ≠ k) : Chain c s0.mem a L := by
  obtain ⟨n, v, h, e, b, p, d⟩ := code_near hK hI h
  cases h
  have := hR.image.2
  rw [← e, ← hT]
  exact chain_decodes hR.image.1 (hI.1 ▸ unpack_lt _) (hT ▸ h2.ok) count b (hT ▸ d) (fun _ => hI.lookup hh hk)
    (p.imp (hT ▸ ·) (by omega))
theorem kf_out : isOut kf = false := by decide +kernel
end Small
