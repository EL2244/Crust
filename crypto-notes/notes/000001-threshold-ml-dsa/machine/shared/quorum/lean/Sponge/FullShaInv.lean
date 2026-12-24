import Sponge.FullShaIr
import Sponge.FullShaLang
/-! What a run of the lowered kem_sha on oracles does. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir

section
variable (G : Nat → Nat → List Nat → List (List Nat))
def readOne (r : Nat) : Processor.K Unit := fun κ => K.get fun v => K.get fun _ => puts (G r 31 v) κ
def readThree (r : Nat) : Processor.K Unit := fun κ => K.get fun v => K.get fun _ => K.get fun _ => K.get fun _ => K.get fun _ => puts (G r 6 v) κ
/-- Rate and suffix are revealed in the branches, addresses and lengths in the first call. G gives the leakage of the code. -/
def shaRead : Processor.K Unit := fun κ => K.get fun x => if x = [1] then readOne G 168 κ else K.get fun x => if x = [1] then readOne G 136 κ else
  K.get fun x => if x = [1] then readThree G 136 κ else K.get fun _ => readThree G 72 κ
end
/-- One or two calls of hash functions. -/
def Hashes (l : Events) : Prop := ∃ d p o, l = [.hash d p o] ∨ ∃ d' p' o', l = [.hash d' p' o', .hash d p o]
variable {E : Env} {fp fr dep io r d o lo a la b lb : Nat} {s s' : Ir.St} {t : Events} {z : Bool}
structure Holding (s : Ir.St) (io o lo a la b lb : Nat) : Prop where
  (v0 : s.var 0 = io) (v4 : s.var 4 = o) (v5 : s.var 5 = lo) (v6 : s.var 6 = a) (v7 : s.var 7 = la) (v8 : s.var 8 = b) (v9 : s.var 9 = lb)
theorem Holding.same {s1 : Ir.St} (h : Holding s io o lo a la b lb) (k : Same 10 s s1) : Holding s1 io o lo a la b lb :=
  ⟨(k.var 0 (by decide)).trans h.v0, (k.var 4 (by decide)).trans h.v4, (k.var 5 (by decide)).trans h.v5, (k.var 6 (by decide)).trans h.v6,
    (k.var 7 (by decide)).trans h.v7, (k.var 8 (by decide)).trans h.v8, (k.var 9 (by decide)).trans h.v9⟩
/-- The ranges are there, and the output holds the stream at x. -/
structure Hashed (O : Oracle) (s s' : Ir.St) (o lo a la b lb : Nat) (x : Bytes → Dom × Bytes) : Prop where
  out : inside s.write o lo = true
  one : apart (a, la) (o, lo) ∧ inside (s.read ++ s.write) a la = true
  two : apart (b, lb) (o, lo) ∧ inside (s.read ++ s.write) b lb = true
  done : s'.done = s.done
  size : s'.mem.size = s.mem.size
  mem : ∀ y, inside (s.read ++ s.write) y 1 = true → rd s'.mem y = rd (splice s.mem o (stream O (x (bytes s.mem a la ++ bytes s.mem b lb)).1
    (x (bytes s.mem a la ++ bytes s.mem b lb)).2 lo).toArray) y
theorem Hashed.same {O x} {s1 : Ir.St} (k : Same 10 s s1) (h : Hashed O s1 s' o lo a la b lb x) : Hashed O s s' o lo a la b lb x := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rw [k.write] at h1; rw [k.read, k.write] at h2 h3 h6; rw [k.done] at h4; rw [k.mem] at h5 h6
  exact ⟨h1, h2, h3, h4, h5, h6⟩
theorem two_run {en f c k} (hP : E.P f = some (.hook c 2)) (H : Holding s io o lo a la b lb) (h : exec E en fp fr (callTwo f k) s = some (t, z, s')) :
    ∃ s1 u, Holding s1 io o lo a la b lb ∧ s1.read = s.read ∧ s1.write = s.write ∧ Hashed E.O s s1 o lo a la b lb (c, ·) ∧
      s1.mem = splice s.mem o (stream E.O c (bytes s.mem a la ++ bytes s.mem b lb) lo).toArray ∧
      t = .leak [io, a, la, b, lb, o, lo] :: .hash c [la, lb] lo :: u ∧ exec E en fp fr k s1 = some (u, z, s') := by
  replace h := two_inv hP h
  obtain ⟨s1, k1, h⟩ := h
  rw [H.v0, H.v4, H.v5, H.v6, H.v7, H.v8, H.v9] at h
  cases e : hook E c 2 [io, a, la, b, lb, o, lo] s1 with
  | none => rw [e] at h; cases h
  | some x =>
    obtain ⟨x1, x2, x3, rfl⟩ := hook2_inv e
    rw [e] at h
    obtain ⟨⟨u, z', s2⟩, e1, e2⟩ := Option.map_eq_some_iff.1 (show Option.map _ _ = _ from h)
    cases e2
    have H1 := H.same k1
    exact ⟨{ s1 with mem := splice s1.mem o (stream E.O c (bytes s1.mem a la ++ bytes s1.mem b lb) lo).toArray }, u, ⟨H1.1, H1.2, H1.3, H1.4, H1.5, H1.6, H1.7⟩, k1.read, k1.write,
      .same k1 ⟨x1, x2, x3, rfl, size_splice, fun _ _ => rfl⟩, by rw [← k1.mem], rfl, e1⟩
theorem skip_inv {en} (h : exec E en fp fr .skip s = some (t, z, s')) : t = [] ∧ z = false ∧ s' = s := by
  rw [Ir.exec] at h; cases h; exact ⟨rfl, rfl, rfl⟩
theorem one_run {en f c} (hP : E.P f = some (.hook c 2)) (H : Holding s io o lo a la b lb) (h : exec E en fp fr (callTwo f .skip) s = some (t, z, s')) :
    z = false ∧ Hashed E.O s s' o lo a la b lb (c, ·) ∧ ∃ l, Hashes l ∧ ∀ G r κ, Turns (readOne G r κ) t
      (l ++ (G r 31 [io, a, la, b, lb, o, lo]).map .leak) (κ ()) := by
  obtain ⟨s1, u, -, -, -, h1, -, rfl, h2⟩ := two_run hP H h
  obtain ⟨rfl, rfl, rfl⟩ := skip_inv h2
  exact ⟨rfl, h1, _, ⟨c, [la, lb], lo, .inl rfl⟩, fun G r κ => Turns.get_leak _ (Turns.get_mark (k := fun _ => puts _ κ) (fun _ h => nomatch h)
    (turns_puts _ κ))⟩
attribute [local irreducible] bytes splice store zeroed stream in
theorem three_run {qa : Fn} {c : Nat} (hc : c ≤ 1) (hP : E.P (hkey .shake256 2) = some (.hook .shake256 2))
    (h3 : E.P (hkey .shake128 3) = some (.hook .shake128 3)) (ha : E.P (key "kem_ask") = some (.proc qa))
    (hq : qa.ps = [0, 1, 2, 3, 4, 5, 6, 7] ∧ qa.body.onto .skip = askBody) (H : Holding s io o lo a la b lb)
    (far : ∀ x, inside (s.read ++ s.write) x 1 = true → x < fp + fr ∨ fp + fr + 192 ≤ x) (sz : fp + fr + 192 ≤ s.mem.size)
    (h : exec E (run E dep) fp fr (callTwo (hkey .shake256 2) (askCall c)) s = some (t, z, s')) :
    z = false ∧ Hashed E.O s s' o lo a la b lb (fun M => (.shake128, .replicate 168 0 ++ c :: M)) ∧ ∃ l, Hashes l ∧ ∀ G r κ,
      Turns (readThree G r κ) t (l ++ (G r 6 [io, a, la, b, lb, o, lo]).map .leak) (κ ()) := by
  replace h := two_run hP H h
  obtain ⟨s1, u, H1, r1, w1, D1, m1, rfl, h⟩ := h
  replace h := lea_inv (lea_inv (lea_inv h))
  rw [exec_seq', exec_skip'] at h
  replace h := (andThen_skip _).symm.trans h
  simp only [Ir.exec, ha, List.map_cons, List.map_nil, var_upd, Opd.val, Ref.at, atVar, Nat.reduceEqDiff, if_false, if_true, Option.elim,
    Nat.zero_shiftLeft, Nat.add_zero, H1.v0, H1.v4, H1.v5, H1.v6, H1.v7, H1.v8, H1.v9] at h
  split at h
  case isFalse => cases h
  split at h <;> cases h
  rename_i s2 e
  cases dep with
  | zero => cases e
  | succ dep =>
  have k : exec E (run E dep) (fp + fr) qa.frame askBody = exec E (run E dep) (fp + fr) qa.frame qa.body := by
    rw [← hq.2, exec_onto, exec_seq', exec_skip']; exact funext fun _ => andThen_skip _
  rw [run, ← k, hq.1] at e
  obtain ⟨-, e1, e2, e3⟩ := ask_inv h3 e
  have e1 : u = [.leak [fp + fr + 184], .leak [io, fp + fr + 16, 169, a, la, b, lb, o, lo], .hash .shake128 [169, la, lb] lo] := e1
  have e2 : s2.done = s1.done := e2
  obtain ⟨M, hM⟩ : ∃ M, M = store (zeroed s1.mem (fp + fr + 16) 176) (fp + fr + 184) c 1 := ⟨_, rfl⟩
  have e3 : s2.mem = splice M o (stream E.O .shake128 (bytes M (fp + fr + 16) 169 ++ (bytes M a la ++ bytes M b lb)) lo).toArray := by
    rw [hM]; exact e3
  have sM : M.size = s.mem.size := by rw [hM, size_store, size_zeroed, D1.size]
  have old : ∀ y, inside (s.read ++ s.write) y 1 = true → rd M y = rd s1.mem y := fun y hy => by
    have := far y hy
    rw [hM, rd_store_out (by omega), rd_zeroed, if_neg (by omega)]
  have part : ∀ {x n}, apart (x, n) (o, lo) ∧ inside (s.read ++ s.write) x n = true → bytes M x n = bytes s.mem x n := fun {x n} k =>
    bytes_congr fun i i1 i2 => by
      have := k.1
      simp only [apart] at this
      rw [old i (inside_sub k.2 i1 (by omega)), m1, rd_splice_out (by simp only [List.size_toArray, length_stream]; omega)]
  have front : bytes M (fp + fr + 16) 169 = List.replicate 168 0 ++ [c] := by
    refine List.ext_getElem (by rw [length_bytes', List.length_append, List.length_replicate]; rfl) fun i i1 _ => ?_
    have i1 : i < 169 := by rw [length_bytes'] at i1; exact i1
    have s1' := D1.size
    simp only [bytes, List.getElem_map, List.getElem_range, hM, rd_store, rd_zeroed, size_zeroed, List.getElem_append, List.length_replicate,
      List.getElem_replicate, List.getElem_singleton]
    by_cases j : i < 168
    · rw [if_neg (by omega), if_pos (by omega), dif_pos j]
    · rw [if_pos (by omega), dif_neg j, show fp + fr + 16 + i - (fp + fr + 184) = 0 by omega]; omega
  refine ⟨rfl, ⟨D1.out, D1.one, D1.two, e2.trans D1.done, by show s2.mem.size = _; rw [e3, size_splice, sM], fun y hy => ?_⟩, _,
    ⟨.shake128, [169, la, lb], lo, .inr ⟨.shake256, [la, lb], lo, rfl⟩⟩, fun G r κ => ?_⟩
  · show rd s2.mem y = _
    rw [e3, front, part D1.one, part D1.two, List.append_assoc, List.singleton_append, rd_splice, rd_splice, sM]
    split
    · rfl
    · rename_i n
      rw [old y hy, m1, rd_splice, if_neg (by simpa only [List.size_toArray, length_stream] using n)]
  · rw [e1]
    exact Turns.get_leak _ (Turns.get_mark (k := fun _ => K.get fun _ => K.get fun _ => K.get fun _ => puts _ κ) (fun _ h => nomatch h)
      (Turns.get_leak _ (Turns.get_leak _ (Turns.get_mark (k := fun _ => puts _ κ) (fun _ h => nomatch h) (turns_puts _ κ)))))
theorem sha_inv {qa : Fn} (h1 : E.P (hkey .shake128 2) = some (.hook .shake128 2)) (h2 : E.P (hkey .shake256 2) = some (.hook .shake256 2))
    (h3 : E.P (hkey .shake128 3) = some (.hook .shake128 3)) (ha : E.P (key "kem_ask") = some (.proc qa))
    (hq : qa.ps = [0, 1, 2, 3, 4, 5, 6, 7] ∧ qa.body.onto .skip = askBody) (H : Holding s io o lo a la b lb) (v1 : s.var 1 = r) (v2 : s.var 2 = d)
    (hl : la < 2 ^ 64) (far : ∀ x, inside (s.read ++ s.write) x 1 = true → x < fp + fr ∨ fp + fr + 192 ≤ x) (sz : fp + fr + 192 ≤ s.mem.size)
    (h : exec E (run E dep) fp fr shaBody s = some (t, z, s')) :
    z = false ∧ Four r d (la + lb) ∧ Hashed E.O s s' o lo a la b lb (Kem.Ora.spot r d) ∧ ∃ l, Hashes l ∧ ∀ G κ,
      Turns (shaRead G κ) t (l ++ (G r d [io, a, la, b, lb, o, lo]).map .leak) (κ ()) := by
  have back : ∀ {x s1}, Same 10 (s.set 3 0) s1 → Hashed E.O s1 s' o lo a la b lb x → Hashed E.O s s' o lo a la b lb x := fun k D =>
    have D := Hashed.same k D; ⟨D.1, D.2, D.3, D.4, D.5, D.6⟩
  have H0 : Holding (s.set 3 0) io o lo a la b lb := ⟨H.1, H.2, H.3, H.4, H.5, H.6, H.7⟩
  have tr : ∀ {s1 s2 : Ir.St}, Same 10 (s.set 3 0) s1 → Same 10 s1 s2 → Same 10 (s.set 3 0) s2 := fun x y =>
    ⟨y.mem.trans x.mem, y.read.trans x.read, y.write.trans x.write, y.done.trans x.done, fun j hj => (y.var j hj).trans (x.var j hj)⟩
  have vs : ∀ {s1 : Ir.St}, Same 10 (s.set 3 0) s1 → s1.var 1 = r ∧ s1.var 2 = d := fun x =>
    ⟨(x.var 1 (by decide)).trans v1, (x.var 2 (by decide)).trans v2⟩
  have no : ∀ {A B : Tr} {t u T}, Turns B t u T → Turns (K.get fun x => if x = [1] then A else B) (.leak [0] :: t) u T := fun h =>
    Turns.get_leak (k := fun x => if x = [1] then _ else _) [0] h
  have yes : ∀ {A B : Tr} {t u T}, Turns A t u T → Turns (K.get fun x => if x = [1] then A else B) (.leak [1] :: t) u T := fun h =>
    Turns.get_leak (k := fun x => if x = [1] then _ else _) [1] h
  have fa : ∀ {s1 : Ir.St}, Same 10 (s.set 3 0) s1 → (∀ x, inside (s1.read ++ s1.write) x 1 = true → x < fp + fr ∨ fp + fr + 192 ≤ x) ∧
      fp + fr + 192 ≤ s1.mem.size := fun k => by rw [k.read, k.write, k.mem]; exact ⟨far, sz⟩
  replace h := first_inv h
  obtain ⟨s1, u1, k1, ⟨c1, c2, c3, rfl, h⟩ | ⟨rfl, h⟩⟩ := h
  · obtain ⟨x, D, l, y, w⟩ := one_run h1 (H0.same k1) h
    rw [v1] at c1; rw [v2] at c2; rw [H.v7, H.v9] at c3
    subst c1 c2
    exact ⟨x, .inl ⟨rfl, rfl, c3 hl⟩, back k1 D, l, y, fun G κ => yes (w G _ κ)⟩
  replace h := test_inv h
  obtain ⟨s2, u2, k2, ⟨c1, c2, rfl, h⟩ | ⟨rfl, h⟩⟩ := h
  · obtain ⟨x, D, l, y, w⟩ := one_run h2 (H0.same (tr k1 k2)) h
    rw [(vs k1).1] at c1; rw [(vs k1).2] at c2
    subst c1 c2
    exact ⟨x, .inr (.inl ⟨rfl, rfl⟩), back (tr k1 k2) D, l, y, fun G κ => no (yes (w G _ κ))⟩
  replace k2 := tr k1 k2
  replace h := test_inv h
  obtain ⟨s3, u3, k3, ⟨c1, c2, rfl, h⟩ | ⟨rfl, h⟩⟩ := h
  · obtain ⟨x, D, l, y, w⟩ := three_run (by decide) h2 h3 ha hq (H0.same (tr k2 k3)) (fa (tr k2 k3)).1 (fa (tr k2 k3)).2 h
    rw [(vs k2).1] at c1; rw [(vs k2).2] at c2
    subst c1 c2
    exact ⟨x, .inr (.inr (.inl ⟨rfl, rfl⟩)), back (tr k2 k3) D, l, y, fun G κ => no (no (yes (w G _ κ)))⟩
  replace k3 := tr k2 k3
  replace h := test_inv h
  obtain ⟨s4, u4, k4, ⟨c1, c2, rfl, h⟩ | ⟨rfl, h⟩⟩ := h
  · obtain ⟨x, D, l, y, w⟩ := three_run (by decide) h2 h3 ha hq (H0.same (tr k3 k4)) (fa (tr k3 k4)).1 (fa (tr k3 k4)).2 h
    rw [(vs k3).1] at c1; rw [(vs k3).2] at c2
    subst c1 c2
    exact ⟨x, .inr (.inr (.inr ⟨rfl, rfl⟩)), back (tr k3 k4) D, l, y, fun G κ => no (no (no (Turns.get_leak _ (w G _ κ))))⟩
  · have z3 : s4.var 3 = 0 := (tr k3 k4).var 3 (by decide)
    rw [exec_seq'] at h
    simp [Ir.exec, Ins.run, Opd.val, z3, Out.andThen] at h
end Small
