import Cost.Proof.StepPick
import Rime.Counted.Proof.Outer.MarkReply
open Cost
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 1100
namespace Rime.Counted.Outer
open Classical Finset Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample each)
open Rime.Model (Keys)
open Rime.Shake (Hash Ans)
open Cost.Data (code)
open Rime.Counted.Library.Programs (atop port tuple)
open scoped ENNReal
open Rime.Shake (Under Mid Mark Stage Sent hashed moved wanted markReply markRec settle bare bad)
variable {x : Caps} {E : Library} {δ : ℝ≥0∞} {φ : Fees} {κ : Dues} {v w : Val} {a : ℕ}

instance {n : ℕ} : Cost.Data (Stage n Bytes) := ⟨fun | .live => code (0, ()) | .wait e s mr => code (1, e, s, mr) | .off => code (2, ())⟩
def staged {n : ℕ} (a : ℕ) : Cost.Rep (Stage n Bytes) := fun st w => w = code st ∧
  ∀ e s mr, st = .wait e s mr → (code e).size ≤ a ∧ (code s).size ≤ 2 ^ 23 + 3 ∧ MarkOk mr
theorem bads_made (x : Caps) : Made 500 fun c => ∀ E [Fact (x.ρ ∈ Rime.rows)] (α : Type) [Cost.Data α] (e : Fin x.ρ.n → α × Bytes),
    Ev E (code e) (fun j => ((e j).1, (bad : Mark Bytes))) (sized ((code e).size + 1320)) c 3400 := by
  apply Exists.intro; refine ⟨fun E r α _ e => ?_, ?_⟩
  · have : Has (sized _) e (code e) := ⟨rfl, le_rfl⟩
    have h : Ev E (code e) (fun j => whole ((e j).1, (bad : Mark Bytes))) (table (sized _)) _ _ := inferInstance
    have := Nat.mul_le_mul_right 264 (rows_n r.out)
    refine (ev_stored h).mono (fun _ g => ⟨g, g ▸ (fun_le (k := 264) (g := e) fun j => ?_).trans (by omega)⟩) ?_
    · change (code (e j).1).size + (code (bad : Mark Bytes)).size + 1 ≤ (code (e j).1).size + (code (e j).2).size + 1 + _
      rw [bad_size, Cost.Met.bytes_size]; omega
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem ex_eq {Q α : Type} {R : Q → Type} {J : Port Q R} {p p' : Prog Q R α} {r c n} (e : p = p') (h : Cost.Ex E δ J v p' r c n) : Cost.Ex E δ J v p r c n := e ▸ h
theorem ex_after {Q α : Type} {R : Q → Type} {J : Port Q R} {p : Prog Q R α} {r c c' n k u} (K : ℕ) (h : Cost.Ex E δ J u p r c n)
    (e : run E c' v = pure (u, k)) (hk : k ≤ K := by decide) : Cost.Ex E δ J v p r (.comp c c') (n + K + 1) :=
  (h.after e).mono (fun _ _ => id) (by omega)
abbrev third : Code := .comp .fst (.comp .snd .snd)
abbrev rest : Code := .comp .snd (.comp .snd .snd)
def replyCode (x : Caps) : Code :=
  let fail := Code.pair (.num 2) (.comp (bads_made x).code (.comp .snd rest))
  pick (.comp .fst rest) [.id, rest, pick (.comp .fst third) [fail, .comp (.pair (.num 2) (stored x .snd)) (.pair .id (.comp (two_made x).code
    (.pair .fst (.pair (.comp .fst .snd) (.pair (.comp .fst (.comp .snd third)) (.pair (.comp third third) (.pair (.comp rest third)
      (.comp .snd rest)))))))), fail] 0, rest, rest] 0
theorem reply_ex [Lends E x φ] [Scheme E x κ] [Fact (a + 2 ^ 14 ≤ φ.β)] {p : Description x.G} {i : Fin x.ρ.n} {st} {r : Shake.Reply x.ρ x.W Bytes}
    (hp : p.name.length < 256) (hs : staged a st (code st)) (hr : (code r).size ≤ a) :
    Cost.Ex E δ (atop E (midPort x φ)) (pair (code p) (pair (code i) (pair (code st) (code r)))) (hashed (markReply x.C x.S p i st r))
           (sized (α := Rime.Reply x.G) ((code r).size + 6450)) (replyCode x) (twoWork x κ φ a + 520) := by
  have w : 42073000 ≤ twoWork x κ φ a := Nat.le_add_left _ _
  have same (k : ℕ) (y : Rime.Reply x.G) (e : code r = code y) (t : (code r).fst = num k) (hk : k = 1 ∨ k = 3 ∨ k = 4) :
      Cost.Ex E δ (atop E (midPort x φ)) (pair (code p) (pair (code i) (pair (code st) (code r)))) (pure y : Marking x _)
             (sized ((code r).size + 6450)) (replyCode x) (twoWork x κ φ a + 520) :=
    Ex.mono (Ex.pick (k := k) (m := 7) (c := rest) (by rw [← t]; rfl) (by rcases hk with rfl | rfl | rfl <;> rfl)
      (Ex.pure (h := Ev.by (n := 5) rfl ⟨e, Nat.le_add_right _ _⟩))) (fun _ _ => id)
      (by rcases hk with rfl | rfl | rfl <;> simp only [size_small] <;> omega)
  cases r with
  | one e => cases st <;> exact same 1 (.one e) rfl rfl (by omega)
  | three e l => cases st <;> exact same 3 (.three e l) rfl rfl (by omega)
  | four e => cases st <;> exact same 4 (.four e) rfl rfl (by omega)
  | two e =>
    refine Ex.mono (Ex.pick (k := 2) (m := 7) rfl rfl (n := twoWork x κ φ a + 460) ?_) (fun _ _ => id) (by simp only [size_small]; omega)
    have size : (code (.two e : Shake.Reply x.ρ x.W Bytes)).size = 3 + (code (α := Seconds x Bytes) e).size + 1 := by
      change (num 2).size + _ + 1 = _; simp only [Val.size, size_small]
    have fail (u : Val) : Ev E (pair (code p) (pair (code i) (pair u (code (.two e : Shake.Reply x.ρ x.W Bytes)))))
        (.two fun j => ((e j).1, bad) : Rime.Reply x.G) (sized ((code (.two e : Shake.Reply x.ρ x.W Bytes)).size + 6450))
        (.pair (.num 2) (.comp (bads_made x).code (.comp .snd rest))) 3420 :=
      (Ev.tag 2 (evAfter ((bads_made x).spec E (SecondEntry x.G) e) rfl) fun u g => ⟨by rw [g.1]; rfl, by
        have := g.2; simp only [Val.size, size_small]; omega⟩).le (by simp only [size_small]; omega)
    cases st with
    | live => exact Ex.mono (Ex.pick (k := 0) (m := 7) rfl rfl (Ex.pure (h := fail _))) (fun _ _ => id) (by simp only [size_small]; omega)
    | off => exact Ex.mono (Ex.pick (k := 2) (m := 7) rfl rfl (Ex.pure (h := fail _))) (fun _ _ => id) (by simp only [size_small]; omega)
    | wait e₁ s mr =>
      obtain ⟨h1, h2, h3⟩ := hs.2 _ _ _ rfl
      refine ex_eq (two_eq p i e₁ s mr e) ?_
      refine Ex.mono (Ex.pick (k := 1) (m := 7) rfl rfl (ex_map (n' := 362) (ex_leaves (ex_after 50 ((two_made x).spec E δ φ κ a p i e₁ s mr e
        (pair (code p) (pair (code i) (pair (code e₁) (pair (code s) (pair (code mr) (code (α := Seconds x Bytes) e))))))
        ⟨⟨⟨rfl, params_size hp⟩, hp⟩, ⟨rfl, party_size i⟩, ⟨rfl, h1⟩, ⟨rfl, h2⟩, ⟨rfl, mark_size h3⟩, rfl,
          (by omega : (code (α := Seconds x Bytes) e).size ≤ a)⟩) rfl)
        (two_size h3)) fun y u g => ?_)) (fun _ _ => id) (by simp only [size_small]; omega)
      exact (Ev.tag 2 (ev_stored (ev_snd g.1)) fun u e => ⟨by rw [e]; rfl, by
        have := g.2; rw [e]; simp only [Val.size, size_small]; omega⟩).le (by simp only [size_small]; omega)
def recCode (x : Caps) : Code := .comp (.pair (.comp (.comp .fst .snd) .fst) (.pair (.comp third .fst) (stored x .snd)))
  (.pair .id (certs_made x).code)
def certWork (x : Caps) (κ : Dues) (φ : Fees) (a : ℕ) : ℕ := certsWork x κ φ a 0
theorem rec_ex [Lends E x φ] [Scheme E x κ] [A : Fact (a + 2 ^ 14 ≤ φ.β)] {p : Description x.G} {r : Shake.Rec x.ρ x.W Bytes}
    (hp : p.name.length < 256) (hr : (code r).size ≤ a) :
    Cost.Ex E δ (atop E (midPort x φ)) (pair (code p) (code r)) (hashed (markRec x.C x.S p r))
           (sized (α := RecoveryData x.G) ((code r).size + 4700)) (recCode x) (certWork x κ φ a + 380) := by
  have size : (code r).size = (code r.V).size + ((code r.pub).size + (code (α := Certs x Bytes) r.seals).size + 1) + 1 := rfl
  have := A.out
  have : Fact ((code r.pub).size + 2 ^ 14 ≤ φ.β) := ⟨by omega⟩
  have : Fact ((code (α := Certs x Bytes) r.seals).size + 2 ^ 14 ≤ φ.β) := ⟨by omega⟩
  have := Nat.mul_le_mul_left φ.bit (show (code r.pub).size + (code (α := Certs x Bytes) r.seals).size ≤ a by omega)
  refine ex_eq (rec_eq p r) ?_
  refine Ex.mono (ex_map (n' := 372) (ex_leaves ((certs_made x).spec E δ φ κ (code r.pub).size (code (α := Certs x Bytes) r.seals).size p r.V r.pub r.seals (pair (code p) (code r))
    ⟨⟨⟨rfl, params_size hp⟩, hp⟩, ⟨rfl, (Witness.b_size r.V).le⟩, ⟨rfl, le_rfl⟩, rfl, le_rfl⟩) certs_size) fun y u g => ?_) (fun _ _ => id)
    (by simp only [certWork, certsWork, Nat.add_mul, Nat.mul_add] at *; omega)
  have h1 : Ev E (pair (pair (code p) (code r)) u) r.V exact (.comp (.comp .fst .snd) .fst) 5 := Ev.by rfl rfl
  have h2 : Ev E (pair (pair (code p) (code r)) u) r.pub exact (.comp third .fst) 7 := Ev.by rfl rfl
  refine ((h1.two (h2.two (ev_stored (ev_snd g.1)))).as ?_).le (by omega)
  rintro _ ⟨_, _, rfl, rfl, _, _, rfl, rfl, rfl⟩
  exact ⟨rfl, by have := g.2; simp only [Val.size]; omega⟩

abbrev wantCode (d c : Code) : Code := .comp .ask (.pair (.num 2) (.pair d (.comp .fst c)))
theorem want_ex [Fact (x.ρ ∈ Rime.rows)] {j : Fin x.ρ.n} {mr : Mark Bytes} {c d : Code} {m n : ℕ} (h : MarkOk mr)
    (hd : run E d v = pure (code j, m)) (hc : run E c v = pure (code mr, n)) : Cost.Ex E δ (atop E (midPort x φ)) v (wanted j mr : Marking x _)
      (sized (2 ^ 23 + 3)) (wantCode d c) (m + n + φ.op + 1380) := by
  have := mark_size h; have := party_size j
  refine Ex.mono (ex_down (U := midPort x φ) (z := .inr (j, mr.1)) (a := ()) (s := 1300) (n := m + n + 7) (r := fun _ w => w = code (2, j, mr.1))
    ⟨_, _, by simp only [run, hd, hc]; rfl, rfl, by simp only [size_small]; omega⟩ ?_) (fun _ _ => id) (by simp only [midPort, port]; omega)
  rintro _ rfl
  exact ⟨⟨_, rfl, ⟨rfl, h.1⟩, not_marked⟩, by rw [size_pair mr.1] at *; simp only [size_pair 2, size_pair j, size_nat, size_small]; omega⟩
abbrev offCode : Code := .pair (.num 2) (.num 0)
def settleCode : Code :=
  let mark₂ := Code.comp .snd rest; let mark₅ := Code.comp rest rest; let live := Code.pair .snd (.pair (.num 0) (.num 0))
  pick (.comp .fst (.comp .snd .snd)) [.pair (.num 0) offCode, live,
    .comp (pick (.comp .fst .snd) [.pair (.num 0) offCode, .pair (.pair (.num 1) (.pair (.num 2) (.pair (.comp .fst (.comp rest .fst)) (.comp .snd .snd))))
      (pick (.comp .fst (.comp .snd (.comp .fst .fst))) [.id, .pair (.num 1) (.pair (.comp .snd (.comp .snd (.comp .fst .fst)))
        (.pair (.comp .snd .snd) (.comp mark₂ .fst))), offCode, offCode, offCode] 0)] 0) (.pair .id (wantCode (.comp .fst .fst) mark₂)),
    live, live,
    .comp (pick (.comp .fst .snd) [.pair (.num 0) offCode, .pair (.pair (.num 1) (.pair (.num 5) (.pair (.comp .fst (.comp rest .fst))
      (.pair (.comp .fst (.comp .snd (.comp rest .fst))) (.pair (.comp third (.comp rest .fst)) (.comp .snd .snd)))))) offCode] 0)
      (.pair .id (wantCode (.comp .fst .fst) mark₅))] 0
theorem staged_off {n : ℕ} : staged (n := n) a .off (pair (num 2) (num 0)) := ⟨rfl, nofun⟩
theorem settle_ex [Fact (x.ρ ∈ Rime.rows)] {j : Fin x.ρ.n} {r : Shake.Reply x.ρ x.W Bytes} {m r' o} (hr : (code r).size ≤ a)
    (ho : moveReply (x := x) (.deliver m r') o w) : Cost.Ex E δ (atop E (midPort x φ)) (pair (pair (code j) (code r)) w) (settle x.C j r o)
      (both (sized (2 ^ 24)) (staged a)) settleCode (φ.op + 1700) := by
  obtain ⟨⟨rfl, hs⟩, hm⟩ := ho
  have small : (code o).size ≤ 2 ^ 24 := hs.trans (by norm_num)
  have no {u} : Ev E u ((none, .off) : Option (Sent x.ρ x.W Bytes) × Stage x.ρ.n Bytes) (both (sized (2 ^ 24)) (staged a)) (.pair (.num 0) offCode) 7 :=
    Ev.by rfl ⟨⟨rfl, show 1 ≤ _ by norm_num⟩, staged_off⟩
  rcases o with _ | e | ⟨m, mr⟩ | ⟨e, l⟩ | e | ⟨V, P, b, mr⟩
  · exact Ex.mono (Ex.pick (k := 0) (m := 5) rfl rfl (Ex.pure (h := no))) (fun _ _ => id) (by simp only [size_small]; omega)
  · exact Ex.mono (Ex.pick (k := 1) (m := 5) rfl rfl (Ex.pure (h := Ev.by (n := 5) rfl ⟨⟨rfl, small⟩, rfl, nofun⟩))) (fun _ _ => id)
      (by simp only [size_small]; omega)
  · refine Ex.mono (Ex.pick (k := 2) (m := 5) rfl rfl (ex_map (n' := 180) (want_ex hm rfl rfl) fun s u g => ?_)) (fun _ _ => id)
      (by simp only [size_small]; omega)
    obtain ⟨rfl, g⟩ := g
    cases s with
    | none => cases r <;> exact (Ev.pick (k := 0) (m := 3) rfl rfl no).le (by decide)
    | some s =>
      have sent : (code (some (.two (m, s) : Sent x.ρ x.W Bytes))).size ≤ 2 ^ 24 := by
        change (code (1, 2, m, mr)).size ≤ _ at hs; change (code (1, 2, m, s)).size ≤ _
        simp only [size_pair 1, size_pair 2, size_pair m, size_some] at *; omega
      have head : Ev E (pair (pair (pair (code j) (code r)) (code (some (.two (m, mr) : Model.Message x.ρ x.W)))) (code (some s)))
          (some (.two (m, s) : Sent x.ρ x.W Bytes)) (sized (2 ^ 24)) (.pair (.num 1) (.pair (.num 2) (.pair (.comp .fst (.comp rest .fst))
            (.comp .snd .snd)))) 20 := Ev.by rfl ⟨rfl, sent⟩
      refine Ev.le (Ev.pick (k := 1) (m := 3) rfl rfl (n := 20 + 130 + 1) ((head.two (m' := 130) (r' := staged a) ?_).as
        fun _ ⟨_, _, e, h1, h2⟩ => e ▸ ⟨h1, h2⟩)) (by decide)
      cases r with
      | one e =>
        refine Ev.le (Ev.pick (k := 1) (m := 7) rfl rfl (Ev.by (n := 30) rfl ⟨rfl, ?_⟩)) (by decide)
        rintro _ _ _ ⟨⟩
        exact ⟨(le_pair hr).2, (le_pair g).2, hm⟩
      | two => exact Ev.le (Ev.pick (k := 2) (m := 7) rfl rfl (Ev.by (n := 5) rfl staged_off)) (by decide)
      | three => exact Ev.le (Ev.pick (k := 3) (m := 7) rfl rfl (Ev.by (n := 5) rfl staged_off)) (by decide)
      | four => exact Ev.le (Ev.pick (k := 4) (m := 7) rfl rfl (Ev.by (n := 5) rfl staged_off)) (by decide)
  · exact Ex.mono (Ex.pick (k := 3) (m := 5) rfl rfl (Ex.pure (h := Ev.by (n := 5) rfl ⟨⟨rfl, small⟩, rfl, nofun⟩))) (fun _ _ => id)
      (by simp only [size_small]; omega)
  · exact Ex.mono (Ex.pick (k := 4) (m := 5) rfl rfl (Ex.pure (h := Ev.by (n := 5) rfl ⟨⟨rfl, small⟩, rfl, nofun⟩))) (fun _ _ => id)
      (by simp only [size_small]; omega)
  · refine Ex.mono (Ex.pick (k := 5) (m := 5) rfl rfl (ex_map (n' := 90) (want_ex hm rfl rfl) fun s u g => ?_)) (fun _ _ => id)
      (by simp only [size_small]; omega)
    obtain ⟨rfl, g⟩ := g
    cases s with
    | none => exact (Ev.pick (k := 0) (m := 3) rfl rfl no).le (by decide)
    | some s =>
      refine Ev.le (Ev.pick (k := 1) (m := 3) rfl rfl (Ev.by (n := 60) rfl ⟨⟨rfl, ?_⟩, staged_off⟩)) (by decide)
      change (code (1, 5, V, P, b, mr)).size ≤ _ at hs; change (code (1, 5, V, P, b, s)).size ≤ _
      simp only [size_pair 1, size_pair 5, size_pair V, size_pair P, size_pair b, size_some] at *; omega
end Rime.Counted.Outer
