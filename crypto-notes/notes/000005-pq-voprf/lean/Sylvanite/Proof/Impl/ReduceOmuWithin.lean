import Meta.Num
import Sylvanite.Proof.Impl.ReduceOmuTime
import Sylvanite.Proof.Leak.Bound.HintsTrie
import Sylvanite.Proof.Leak.Bound.Oracle
/-! From bounds on `omu::step` under size hypotheses to `Links.Within`. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce

namespace Sylvanite.Impl
open Params Hash Cost Nizk Consts Leak Leak.Bound

theorem look_of_vals {V} {t : trie.Trie V} (h : Trie.Ok t) {v} (hv : v ∈ vals t) : ∃ k, Trie.look t k = some v := by
  have : ∀ (t : trie.Trie V) p S, Trie.Wf t p S → v ∈ vals t → ∃ k, S k ∧ Trie.find t k p = some v := by
    intro t
    induction t with
    | Empty => intro _ _ _ h; cases h
    | Leaf x w => intro p S h m; exact ⟨x.val, h, by rw [Trie.find_leaf, if_pos rfl, List.mem_singleton.1 m]⟩
    | Branch lo hi a b =>
      intro p S h m
      rcases List.mem_append.1 m with m | m
      · obtain ⟨k, ⟨s, e⟩, f⟩ := a _ _ h.2.1 m
        exact ⟨k, s, by rw [Trie.find_branch (h.1 k s), e]; exact f⟩
      · obtain ⟨k, ⟨s, e⟩, f⟩ := b _ _ h.2.2 m
        exact ⟨k, s, by rw [Trie.find_branch (h.1 k s), e]; exact f⟩
  exact (this t 0 _ h hv).imp fun _ h => h.2

/-- Round numbers for the steps. -/
def omuBudget : Budget where
  N | .light => 2 ^ 16 | .request => 2 ^ 35 | .symbol => 2 ^ 23 | .reply => 2 ^ 32 | .test => 2 ^ 29
    | .judge => 2 ^ 18 | .small => 2 ^ 25 | .publish => 2 ^ 40
  h | .light => 1 | .request => 2 ^ 19 | .symbol => 0 | .reply => 1 | .test => 2 ^ 7
    | .judge => 1 | .small => 0 | .publish => 2 ^ 33
  b | .light => 0 | .request => 2 ^ 25 | .symbol => 0 | .reply => 2 ^ 18 | .test => 2 ^ 23
    | .judge => 2 ^ 18 | .small => 0 | .publish => 2 ^ 39
  nB := 128

structure KeySize (P : Params) (k : keygen.Key) : Prop where
  a : k.a.val.length = P.n * P.n * P.N
  b : k.body.b.val.length = P.n * P.m * P.N
  u : k.body.u.val.length = P.n * ((P.e + 1) * P.m) * P.N
  v : k.body.v.val.length = P.m * ((P.e + 1) * P.m) * P.N
  mx : k.mx.val.length = P.n + P.m
  rows : All (fun r => r.val.length = P.n + (P.e + 1) * P.m ∧ All (fun x => x.val.length = P.N) r.val) k.mx.val

variable (cx : params_ctx.Ctx) (cf : omu.Conf)

/-- A step of class `k` whose input strings have at most `l` bytes. -/
def StepLe (k : Kind) (s : omu.Phase) (o : U8) : Prop := ∀ O (m : RMsg) w l, All (fun v => v.val.length ≤ l) m.val →
  @B Wt.steps _ (@omu.step (Hasher.oracle O) cf cx s o m w)
    (@Of.sylvanite_reduce.omu.step.tr (Hasher.oracle O) oracleTr cf cx s o m w) (fun _ => True)
    ⟨omuBudget.N k + 128 * l, 2 ^ 30 + (match k with | .small | .publish => 0 | _ => 16) * l, omuBudget.h k,
      match k with | .light => 0 + l | _ => omuBudget.b k⟩

structure Phases (P : Params) : Prop where
  hash : ∀ sv, StepLe cx cf .light (.Ready sv) 1#u8
  late : ∀ k0 s tag left inputs right, left.val ≤ 0 → StepLe cx cf .light (.Ready ⟨k0, s, tag, ⟨true, left, inputs⟩, right⟩) 5#u8
  refused : ∀ k0 s tag left inputs right, StepLe cx cf .light (.Ready ⟨k0, s, tag, ⟨false, left, inputs⟩, right⟩) 5#u8
  done : ∀ sv, StepLe cx cf .light (.Ready sv) 6#u8
  dead : ∀ o, StepLe cx cf .light .Dead o
  check : ∀ sv, StepLe cx cf .test (.Ready sv) 3#u8
  tag : ∀ sv, StepLe cx cf .test (.Ready sv) 4#u8
  pair : ∀ sv, sv.tag.val.length ≤ 65534 → StepLe cx cf .test (.Ready sv) 5#u8
  judge : ∀ sv info input out last o, info.val.length ≤ 65534 → input.val.length ≤ 65534 →
    StepLe cx cf .judge (.Judging sv info input out last) o
  symbol : ∀ sv msg sl pts ans j o, ans.val.length ≤ num(1024 * fpBytes) → All (fun v => v.val.length ≤ num(fpBytes)) pts.val →
    P.nMain + P.nChk ≤ pts.val.length → j.val ≤ P.nMain + P.nChk - 1 → StepLe cx cf .symbol (.Asking sv msg sl pts ans j) o
  reply : ∀ sv msg sl pts ans j o, ans.val.length ≤ num(1024 * fpBytes) → All (fun v => v.val.length ≤ num(fpBytes)) pts.val →
    StepLe cx cf .reply (.Asking sv msg sl pts ans j) o
  request : ∀ sv, KeySize P sv.s.key → All (fun v => v.mu.val.length = P.nMain + P.nChk ∧
    v.gamma.val.length = P.nMain + P.nChk) (vals sv.s.seen) → StepLe cx cf .request (.Ready sv) 2#u8
  undone : ∀ st o, StepLe cx cf .small (.Undone st) o
  coins : ∀ st cs o, cs.val.length ≤ 3 → StepLe cx cf .small (.Coins st cs) o
  put : ∀ st p i o, All (fun v => v.1.val.length ≤ 16777216) p.entries.val → StepLe cx cf .small (.Putting st p i) o
  publish : ∀ st cs o, cs.val.length ≤ 4 → cf.cs.val.length ≤ 64 → st.a.val.length ≤ 262144 →
    st.b.val.length ≤ 262144 → st.u.val.length ≤ 524288 → st.v.val.length ≤ 524288 →
    StepLe cx cf .publish (.Coins st cs) o

variable {cx cf}

theorem longest (m : RMsg) (h : Cost.Short (ofMsg m)) :
    ∃ l < 2 ^ 31, l ≤ size (ofMsg m) ∧ All (fun v => v.val.length ≤ l) m.val := by
  have : ∀ m : List (alloc.vec.Vec U8), (∀ v ∈ m, v.val.length < 2 ^ 31) →
      ∃ l < 2 ^ 31, l ≤ size (m.map fun v => bytesV v.val) ∧ All (fun v => v.val.length ≤ l) m := by
    intro m
    induction m with
    | nil => exact fun _ => ⟨0, by decide, Nat.zero_le _, nofun⟩
    | cons v m ih =>
      intro h
      obtain ⟨l, a, b, c⟩ := ih fun x hx => h x (.tail _ hx)
      have := h v (.head _)
      refine ⟨max l v.val.length, by omega, ?_, List.forall_mem_cons.2 ⟨by simp, fun x hx => (c x hx).trans (by simp)⟩⟩
      simp only [size, List.map_cons, List.sum_cons, length_bytesV] at b ⊢; omega
  exact this _ fun v hv => length_bytesV v.val ▸ h.2 _ (List.mem_map_of_mem hv)

theorem StepLe.fits {k s o} (h : StepLe cx cf k s o) {m w} (hs : Cost.Short (ofMsg m))
    (ht : ((omuProgram cf cx).code s o m w).Total) : ((omuProgram cf cx).code s o m w).Fits
      (omuBudget.N k + omuBudget.nB * size (ofMsg m)) (omuBudget.h k) (omuBudget.b k + size (ofMsg m)) := fun O => by
  obtain ⟨l, l1, l2, l3⟩ := longest m hs
  obtain ⟨a, e⟩ := ok_of_isSome (ht O)
  obtain ⟨-, w1, w2, w3, w4, -⟩ := (h O m w l l3).within e
  refine ⟨w1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ l2) _), w2, w3.trans ?_, fun x hx => ?_⟩
  · cases k <;> simp only [omuBudget] <;> omega
  · have := (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (f := List.length) hx)).trans w3
    have := w4 x hx
    cases k <;> simp only [omuBudget] at * <;> omega

variable {P : Params} {C : Consts P} {e : ℕ} [NeZero e] {b₀ : ZMod P.q}
  [Fact (Irreducible (Polynomial.X ^ e - Polynomial.C b₀))] [Fintype (Kx e b₀)]
  {c : ClientCfg P (Kx e b₀)} {kc : KeyCfg P} {wf : Ctx.WF cx C} {h : C.Fits} {f : ProofFits c kc}

theorem Links.keySize (F : Links wf h f) {k k₁ s t} (r : F.St k k₁ s t) : KeySize P s.key := by
  let _ := Hashing.oracle 0
  obtain ⟨-, a, b, u, v, mx⟩ := (r 0).key
  obtain ⟨m1, m2⟩ := F.ok 0 _ _ mx
  have sh := (params_a_of_eq F.ha wf.rg.zq wf.pa).2.1
  rw [sh.n, sh.m] at m1 m2
  rw [sh.nb] at m2
  refine ⟨a.len, b.len, u.len, v.len, m1, fun x hx => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have := m2 i (m1 ▸ hi)
  rw [getElem!_pos s.key.mx.val i hi] at this
  refine ⟨this.len, fun y hy => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  have := (this.row j (this.len ▸ hj)).len
  rwa [getElem!_pos _ j hj] at this

theorem Links.within (F : Links wf h f) (ok : ConfOk (kc := kc) cf) (H : Phases cx cf P) (k₀ k₁ M mat) :
    F.Within cf k₀ k₁ M mat omuBudget where
  fuel k := by cases k <;> decide
  serve k n l d r s o m w i hs := by
    have ht : ((omuProgram cf cx).code s o m w).Total := code_total fun O => i.step (cf := cf) O m rfl w
    have sm := wf.num.small
    obtain ⟨ms, i⟩ : ∃ ms, F.Inv k k₀ k₁ n l d r s o ms := ⟨_, i⟩
    unfold Budget.Holds
    cases i with
    | hash => exact (H.hash _).fits hs ht
    | check => exact (H.check _).fits hs ht
    | tag => exact (H.tag _).fits hs ht
    | done => exact (H.done _).fits hs ht
    | judging _ a => exact (H.judge _ _ _ _ _ _ (by omega) (by omega)).fits hs ht
    | eval g =>
      obtain ⟨t, g1, -⟩ := g.1
      let _ := Hashing.oracle 0
      exact (H.request _ (F.keySize g1.st) fun v hv =>
        let ⟨key, e⟩ := look_of_vals (g1.st 0).seenOk hv; (g1.st 0).slots key v e).fits hs ht
    | @pair _ sv _ _ g =>
      rcases g.2 with a | a
      · obtain ⟨k0, s, tag, ⟨_, left, inputs⟩, right⟩ := sv
        obtain rfl := a
        exact ((H.refused _ _ _ _ _ _).fits hs ht).mono (Nat.add_le_add_right (show 2 ^ 16 ≤ 2 ^ 29 by decide) _)
          (show 1 ≤ 2 ^ 7 by decide) (Nat.add_le_add_right (Nat.zero_le _) _)
      · exact (H.pair _ (by omega)).fits hs ht
    | @late sv _ _ g =>
      obtain ⟨k0, s, tag, ⟨_, left, inputs⟩, right⟩ := sv
      rcases g.2 with a | ⟨-, a, _, _, b⟩
      · obtain rfl := a; exact (H.refused _ _ _ _ _ _).fits hs ht
      · obtain rfl := b.ok; exact (H.late _ _ _ _ _ _ a).fits hs ht
    | @asking _ sv msg sl pts ans j _ _ _ xs _ i hi _ g _ hM hj ha =>
      let _ := Hashing.oracle 0
      have hp : ofMsg pts = List.ofFn fun j => encF (xs j) := (hM 0).pts
      have l1 : pts.val.length = P.nMain + P.nChk := by simpa [ofMsg] using congrArg List.length hp
      have l2 : ans.val.length ≤ num(1024 * fpBytes) := by rw [← length_bytesV, ha, length_encTo _ hi.le]; omega
      have l3 : All (fun v => v.val.length ≤ num(fpBytes)) pts.val := fun v hv => by
        have : bytesV v.val ∈ ofMsg pts := List.mem_map_of_mem hv
        rw [hp] at this
        obtain ⟨x, e⟩ := List.mem_ofFn.1 this
        show v.val.length ≤ num(fpBytes)
        rw [← length_bytesV, ← e, length_encF]
      simp only [kindOf']
      split
      · exact (H.reply _ _ _ _ _ _ _ l2 l3).fits hs ht
      · exact (H.symbol _ _ _ _ _ _ _ l2 l3 l1.ge (by omega)).fits hs ht
  pub s o m w i hs := by
    have ht := i.total F ok o m w rfl
    obtain ⟨ws, i⟩ : ∃ ws, PubInv (c := c) (kc := kc) wf cf k₀ k₁ M mat s ws := ⟨_, i⟩
    unfold Budget.Holds
    cases i with
    | undone => exact (H.undone _ _).fits hs ht
    | dead => exact (H.dead _).fits hs ht
    | putting _ a => exact (H.put _ _ _ _ a).fits hs ht
    | coins st a =>
      simp only [kindOf']
      split
      · obtain ⟨s1, s2, s3, -, s5, -⟩ := wf.num.small
        have t : (P.e + 1) * P.m ≤ 2 * 16 := Nat.mul_le_mul (by omega) s3
        exact (H.publish _ _ _ a ok.len (st.a.len.trans_le (Nat.mul_le_mul (Nat.mul_le_mul s2 s2) s1))
          (st.b.len.trans_le (Nat.mul_le_mul (Nat.mul_le_mul s2 s3) s1))
          (st.u.len.trans_le (Nat.mul_le_mul (Nat.mul_le_mul s2 t) s1))
          (st.v.len.trans_le (Nat.mul_le_mul (Nat.mul_le_mul s3 t) s1))).fits hs ht
      · exact (H.coins _ _ _ (by omega)).fits hs ht

end Sylvanite.Impl
