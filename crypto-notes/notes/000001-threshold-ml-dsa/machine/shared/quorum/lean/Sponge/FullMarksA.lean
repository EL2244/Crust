import Sponge.FullDef
import Sponge.FiveBytes
import Kem.ProofA
import Lang.Link
/-! The hash function of ML-KEM on the five functions over Keccak-f, and on the sponge as code. -/
namespace Threshold.Lang.Marks
open Sponge (keccakF)
open Processor (Few)

theorem five_short (π : Sponge.St → Sponge.St) {d : Dom} {x : Bytes} (h : ¬(d = .shake128 ∧ 168 ≤ x.length)) (j : Nat) :
    Sponge.Five.sponge π (d, x, j) = Sponge.sponge π (d, x, j) := if_neg h
theorem stream_short {d : Dom} {x : Bytes} (h : ¬(d = .shake128 ∧ 168 ≤ x.length)) (n : Nat) :
    stream keccakOracle d x n = stream (Sponge.Five.sponge keccakF) d x n := by
  unfold stream
  simp only [five_short keccakF h, Sponge.sponge_keccak]
theorem stream_of {O : Oracle} {d x} {g : Nat → Nat} (h : ∀ j i, O (d, x, j) i = Fin.ofNat 256 (g (64 * j + i))) (hg : ∀ p, g p < 256) (n : Nat) :
    stream O d x n = (List.range n).map g := by
  rw [stream_eq_map]
  refine List.map_congr_left fun p _ => ?_
  unfold byteAt
  rw [h]
  show g (64 * (p / 64) + p % 64) % 256 = g p
  rw [Nat.div_add_mod, Nat.mod_eq_of_lt (hg p)]
theorem sponge_lt (r d : Nat) (M : Bytes) (p : Nat) : Keccak.sponge r d M p < 256 := Sponge.byte_lt ..
theorem at_keccak (r : Nat) (P : Bytes) (p : Nat) (h0 : 0 < r) (h1 : r ≤ 200) :
    Nat.repeat keccakF (p / r) (Sponge.absorb keccakF r (P.length / r) (fun _ => 0) P) (.ofNat 200 (p % r)) =
      Fin.ofNat 256 (Keccak.byte (Nat.repeat Keccak.f (p / r) (Keccak.absorb r (P.length / r) (Array.replicate 25 0) P)) (p % r)) := by
  have := Nat.mod_lt p h0
  rw [← Sponge.lanesOf_zero, ← Sponge.lanesOf_absorb h1, ← Sponge.lanesOf_repeat]
  generalize Nat.repeat keccakF _ _ = s
  refine Fin.ext ?_
  rw [← Sponge.byte_lanesOf, Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (show p % r < 200 by omega), Nat.mod_eq_of_lt (Sponge.byte_lt ..)]
theorem stream_sha3 {t r : Nat} (h : t = 0 ∧ r = 136 ∨ t = 1 ∧ r = 72) (M : Bytes) (n : Nat) :
    stream (Sponge.Five.sponge keccakF) .shake128 (.replicate 168 0 ++ t :: M) n = Kem.sha r 6 n M := by
  have l : Dom.shake128 = .shake128 ∧ 168 ≤ (List.replicate 168 0 ++ t :: M).length := ⟨rfl, by
    rw [List.length_append, List.length_replicate]; omega⟩
  have g : (List.replicate 168 0 ++ t :: M).getD 168 0 = t := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq List.length_replicate), List.length_replicate]; rfl
  have dr : (List.replicate 168 0 ++ t :: M).drop 169 = M := by
    rw [show List.replicate 168 0 ++ t :: M = (List.replicate 168 0 ++ [t]) ++ M by rw [List.append_assoc]; rfl]
    exact List.drop_left' (by rw [List.length_append, List.length_replicate]; rfl)
  generalize List.replicate 168 0 ++ t :: M = x at l g dr
  have hr : Sponge.Five.rate .shake128 x = r := by
    unfold Sponge.Five.rate; rw [if_pos l, g]; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hp : Sponge.Five.padded .shake128 x = Keccak.pad r 6 M := by unfold Sponge.Five.padded; rw [if_pos l, hr, dr]
  refine stream_of (g := Keccak.sponge r 6 M) (fun j i => ?_) (sponge_lt _ _ _) n
  rw [Sponge.Five.sponge_eq, hr, hp]
  exact at_keccak r _ _ (by omega) (by omega)
theorem stream_128 {M : Bytes} (h : M.length < 168) (n : Nat) : stream (Sponge.Five.sponge keccakF) .shake128 M n = Kem.sha 168 31 n M :=
  (stream_short (d := .shake128) (fun z => by omega) n).symm.trans (stream_of (g := Keccak.sponge 168 31 M) (fun _ _ => Keccak.oracle_eq ..) (sponge_lt _ _ _) n)
theorem stream_256 (M : Bytes) (n : Nat) : stream (Sponge.Five.sponge keccakF) .shake256 M n = Kem.sha 136 31 n M :=
  (stream_short (d := .shake256) (fun z => by cases z.1) n).symm.trans (stream_of (g := Keccak.sponge 136 31 M) (fun _ _ => Keccak.oracle_eq ..) (sponge_lt _ _ _) n)

theorem few_nil : Few ([] : Events) := fun _ _ m => nomatch m
theorem few_append {t u : Events} (h : Few t) (h' : Few u) : Few (t ++ u) := fun l n m => (List.mem_append.1 m).elim (h l n) (h' l n)
theorem few_one {e : Ev Store} (h : ∀ d l n, e ≠ .hash d l n) : Few [e] := fun _ _ m => absurd (List.mem_singleton.1 m).symm (h _ _ _)
theorem lift_run {α : Type} (m : StateM Events α) (t : Events) : (OptionT.lift m : Run α).run.run t = (some (m.run t).1, (m.run t).2) := rfl

/-- x ends with a value in P, and shows leakage only. -/
def Quiet {α : Type} (x : Run α) (P : α → Prop) : Prop := ∀ t, ∃ a w, x.run.run t = (some a, t ++ w) ∧ noLeak w = [] ∧ Few w ∧ P a
variable {α β : Type} {O : Oracle} {s : St}
theorem Quiet.bind {x : Run α} {f : α → Run β} {R P} (h : Quiet x R) (hf : ∀ a, R a → Quiet (f a) P) : Quiet (x >>= f) P := fun t => by
  obtain ⟨a, w, e, n, k, r⟩ := h t
  obtain ⟨b, w', e', n', k', p⟩ := hf a r (t ++ w)
  refine ⟨b, w ++ w', ?_, by rw [noLeak_append, n, n']; rfl, few_append k k', p⟩
  rw [bind_run, e, ← List.append_assoc]; exact e'
theorem Quiet.pure {a : α} {P : α → Prop} (h : P a) : Quiet (pure a) P := fun t =>
  ⟨a, [], congrArg (Prod.mk _) (List.append_nil t).symm, rfl, few_nil, h⟩
theorem q_emit (e : Ev Store) (h : e.isLeak = true) (k : Few [e]) : Quiet (OptionT.lift (keepAll e)) fun _ => True := fun _ =>
  ⟨(), [e], rfl, by simp [noLeak, h], k, trivial⟩
theorem q_value {e : Expr} {v : Nat} (h : e.eval s = some v) : Quiet (value keepAll s e) (· = v) := by
  refine (q_emit _ rfl (few_one fun _ _ _ h => by cases h)).bind fun _ _ => ?_
  rw [h]; exact .pure rfl
theorem q_shown {e : Expr} {v : Nat} (h : e.eval s = some v) : Quiet (shown keepAll s e) (· = v) :=
  (q_value h).bind fun _ z => (q_emit _ rfl (few_one fun _ _ _ h => by cases h)).bind fun _ _ => .pure z
theorem q_check {b : Bool} (h : b = true) : Quiet (check keepAll b) fun _ => True := by subst h; exact .pure trivial
theorem q_whole (a : Nat) : Quiet (region keepAll s (whole a)) (· = ⟨a, 0, (s.arr a).size⟩) :=
  (q_shown (v := 0) rfl).bind fun _ z => (q_shown (v := (s.arr a).size) rfl).bind fun _ z' => by
    subst z z'
    exact (q_check (decide_eq_true (Nat.le_of_eq (Nat.zero_add _)))).bind fun _ _ => .pure rfl
theorem q_wholes : ∀ l : List Nat, Quiet ((l.map whole).mapM (region keepAll s)) (· = l.map fun a => (⟨a, 0, (s.arr a).size⟩ : Region))
  | [] => .pure rfl
  | a :: l => by
    rw [List.map_cons, List.mapM_cons]
    exact (q_whole a).bind fun _ z => (q_wholes l).bind fun _ z' => .pure (by rw [z, z']; rfl)
theorem change_ne {a b : Nat} {f} (h : a ≠ b) : (s.change a f).arr b = s.arr b := by
  simp [St.change, St.arr, Array.getD_eq_getD_getElem?, Array.getElem?_modify, h]
theorem change_eq {a : Nat} {f} (h : a < s.arrs.size) : (s.change a f).arr a = f (s.arr a) := by
  simp [St.change, St.arr, Array.getD_eq_getD_getElem?, Array.getElem?_modify, Array.getElem?_eq_getElem h]
theorem q_xof (d : Dom) (l : List Nat) (k : Few [Ev.hash (σ := Store) d (l.map fun a => (s.arr a).size) (s.arr 0).size]) :
    Quiet (exec (askO O) keepAll (.xof d (whole 0) (l.map whole)) s)
      (· = s.write ⟨0, 0, (s.arr 0).size⟩ (stream O d (l.flatMap fun a => (s.arr a).toList) (s.arr 0).size).toArray) := by
  refine (q_wholes l).bind fun rs z => (q_whole 0).bind fun r z' => ?_
  subst z z'
  refine (q_emit _ rfl (by rw [List.map_map]; exact k)).bind fun _ _ => Quiet.bind
    (R := (· = stream O d (l.flatMap fun a => (s.arr a).toList) (s.arr 0).size)) (fun t => ⟨_, [], ?_, rfl, few_nil, rfl⟩) fun y z => .pure ?_
  · rw [lift_run, xof_askO, List.append_nil, List.flatMap_map]
    simp only [St.read, slice_all rfl]
  · rw [z]
theorem write_zero {y : Vec} (h0 : 0 < s.arrs.size) (hy : y.size = (s.arr 0).size) : (s.write ⟨0, 0, (s.arr 0).size⟩ y).arr 0 = y := by
  rw [St.write, change_eq h0, splice_all rfl hy]
theorem Quiet.mono {x : Run α} {P R : α → Prop} (h : Quiet x P) (k : ∀ a, P a → R a) : Quiet x R := fun t =>
  have ⟨a, w, e, n, f, p⟩ := h t; ⟨a, w, e, n, f, k a p⟩
theorem size_stream (d x n) : (stream O d x n).toArray.size = n := by rw [List.size_toArray, length_stream]
theorem q_then {c a b v P} (h : c.eval s = some v) (hv : v ≠ 0) (k : Quiet (exec (askO O) keepAll a s) P) :
    Quiet (exec (askO O) keepAll (.ite c a b) s) P := by
  refine (q_shown h).bind fun _ z => ?_
  subst z
  simp only [hv, if_false]; exact k
theorem q_else {c a b P} (h : c.eval s = some 0) (k : Quiet (exec (askO O) keepAll b s) P) :
    Quiet (exec (askO O) keepAll (.ite c a b) s) P := by
  refine (q_shown h).bind fun _ z => ?_
  subst z
  simp only [if_true]; exact k

def Pairs (r d n : Nat) : Prop := r = 168 ∧ d = 31 ∧ n < 168 ∨ r = 136 ∧ d = 31 ∨ r = 136 ∧ d = 6 ∨ r = 72 ∧ d = 6
theorem ask_body {v : Nat} (hv : v = 0 ∨ v = 1) (y a b : Vec) :
    Quiet (exec (askO O) keepAll KCode.Ora.kem_ask.body (KCode.Ora.kem_ask.head.frame [v] [y, a, b]))
      fun t => t.arr 0 = (stream O .shake128 (.replicate 168 0 ++ v :: (a.toList ++ b.toList)) y.size).toArray := by
  generalize z : KCode.Ora.kem_ask.head.frame [v] [y, a, b] = s
  have v0 : s.var 0 = v := by rw [← z]; rfl
  have a0 : s.arr 0 = y := by rw [← z]; rfl
  have a1 : s.arr 1 = a := by rw [← z]; rfl
  have a2 : s.arr 2 = b := by rw [← z]; rfl
  have a3 : s.arr 3 = zeros 169 := by rw [← z]; rfl
  have sz : s.arrs.size = 4 := by rw [← z]; rfl
  clear z
  show Quiet (exec (askO O) keepAll (.seq (.put 3 (.lit 168) (.var 0)) (.xof .shake128 (whole 0) ([3, 1, 2].map whole))) s) _
  refine Quiet.bind (R := (· = s.change 3 (wr · 168 v))) ((q_shown (s := s) (e := .lit 168) (v := 168) rfl).bind fun _ z =>
    (q_value (s := s) (e := .var 0) (v := v) (congrArg some v0)).bind fun _ z' => ?_) fun s' z => ?_
  · rw [z, z']
    exact (q_check (decide_eq_true (by rw [a3, size_zeros]; decide))).bind fun _ _ => .pure rfl
  have b0 : s'.arr 0 = y := by rw [z, change_ne (by decide), a0]
  have b1 : s'.arr 1 = a := by rw [z, change_ne (by decide), a1]
  have b2 : s'.arr 2 = b := by rw [z, change_ne (by decide), a2]
  have b3 : (s'.arr 3).toList = List.replicate 168 0 ++ [v] := by
    rw [z, change_eq (by omega), a3]
    rcases hv with rfl | rfl <;> decide +kernel
  refine (q_xof (O := O) (s := s') .shake128 [3, 1, 2] fun l n m k => ?_).mono fun t e => ?_
  · have m := List.mem_singleton.1 m
    injection m with m1 m2
    exact absurd (by rw [m2]; rfl) k
  · rw [e, write_zero (by rw [z]; simp [St.change, sz]) (size_stream ..)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, b0, b1, b2, b3, List.append_assoc, List.singleton_append]
theorem new_sha {r d : Nat} (y a b : Vec) (h : Pairs r d (a.size + b.size)) :
    Quiet (exec (askO (Sponge.Five.sponge keccakF)) keepAll KCode.Ora.kem_sha.body (KCode.Ora.kem_sha.head.frame [r, d] [y, a, b]))
      fun t => (t.arr 0).toList = Kem.sha r d y.size (a.toList ++ b.toList) := by
  refine Quiet.bind (R := (· = (KCode.Ora.kem_sha.head.frame [r, d] [y, a, b]).set 2 0))
    ((q_value (v := 0) rfl).bind fun _ z => .pure (by rw [z])) fun s z => ?_
  have v0 : s.var 0 = r := by rw [z]; rfl
  have v1 : s.var 1 = d := by rw [z]; rfl
  have a0 : s.arr 0 = y := by rw [z]; rfl
  have a1 : s.arr 1 = a := by rw [z]; rfl
  have a2 : s.arr 2 = b := by rw [z]; rfl
  have sz : 0 < s.arrs.size := by rw [z]; exact (by decide : 0 < 3)
  clear z
  generalize hO : Sponge.Five.sponge keccakF = O
  have two : ∀ e : Dom, (e = .shake128 → a.size + b.size < 168) → Quiet (exec (askO O) keepAll (.xof e (whole 0) ([1, 2].map whole)) s)
      (· = s.write ⟨0, 0, (s.arr 0).size⟩ (stream O e (a.toList ++ b.toList) (s.arr 0).size).toArray) := fun e he =>
    (q_xof (O := O) (s := s) e [1, 2] fun l n m _ => by
      have m := List.mem_singleton.1 m
      injection m with m1 m2
      rw [m2]; simpa [a1, a2] using he m1.symm).mono fun t k => by
        simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil, a1, a2] using k
  have two' : ∀ e : Dom, (e = .shake128 → a.size + b.size < 168) → Quiet (exec (askO O) keepAll (.xof e (whole 0) ([1, 2].map whole)) s)
      fun t => (t.arr 0).toList = stream O e (a.toList ++ b.toList) y.size := fun e he =>
    (two e he).mono fun t k => by rw [k, write_zero sz (size_stream ..), a0]
  have three : ∀ v, v = 0 ∧ r = 136 ∨ v = 1 ∧ r = 72 → Quiet (exec (askO O) keepAll (.seq (.xof .shake256 (whole 0) ([1, 2].map whole))
      (.call KCode.Ora.kem_ask.head KCode.Ora.kem_ask.body KCode.Ora.kem_ask.res none [.lit v] ([0, 1, 2].map whole))) s)
      fun t => (t.arr 0).toList = Kem.sha r 6 y.size (a.toList ++ b.toList) := fun v hv => by
    refine (two .shake256 (fun e => by cases e)).bind fun u z => ?_
    have b0 : (u.arr 0).size = y.size := by rw [z, write_zero sz (size_stream ..), size_stream, a0]
    have b1 : u.arr 1 = a := by rw [z, St.write, change_ne (by simp), a1]
    have b2 : u.arr 2 = b := by rw [z, St.write, change_ne (by simp), a2]
    have bz : 0 < u.arrs.size := by rw [z]; simpa [St.write, St.change] using sz
    clear z
    refine Quiet.bind (R := (· = [v])) ?_ fun vs z => (q_wholes [0, 1, 2]).bind fun rs z' => ?_
    · rw [List.mapM_cons]
      exact (q_value (s := u) (e := .lit v) (v := v) rfl).bind fun _ z => Quiet.bind (R := (· = [])) (.pure rfl) fun _ z' => .pure (by rw [z, z'])
    subst z z'
    have rd : List.map u.read (List.map (fun a => (⟨a, 0, (u.arr a).size⟩ : Region)) [0, 1, 2]) = [u.arr 0, a, b] := by
      simp only [List.map_cons, List.map_nil, St.read, slice_all rfl, b1, b2]
    refine (q_check rfl).bind fun _ _ => ?_
    rw [rd]
    refine (ask_body (O := O) (hv.imp And.left And.left) (u.arr 0) a b).bind fun t e => (q_value (v := 0) rfl).bind fun _ _ => .pure ?_
    show ((u.write ⟨0, 0, (u.arr 0).size⟩ (t.arr 0)).arr 0).toList = _
    rw [write_zero bz (by rw [e, size_stream]), e, b0, ← hO, stream_sha3 hv]
  have lim : W.lim .u64 = 18446744073709551616 := by decide
  rcases h with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have l1 : (s.arr 1).size < 168 := by rw [a1]; omega
    have l2 : (s.arr 2).size < (168 + W.lim .u64 - (s.arr 1).size) % W.lim .u64 := by rw [a1, a2, lim]; omega
    refine q_then (v := bit (s.var 0 = 168) &&& bit (s.var 1 = 31) &&& bit ((s.arr 1).size < 168) &&&
      bit ((s.arr 2).size < (168 + W.lim .u64 - (s.arr 1).size) % W.lim .u64)) rfl (by simp only [bit, if_pos v0, if_pos v1, if_pos l1, if_pos l2]; decide) ?_
    rw [← stream_128 (by rw [List.length_append, Array.length_toList, Array.length_toList]; exact h), hO]
    exact two' _ fun _ => h
  all_goals
    refine q_else (show some (bit (s.var 0 = 168) &&& bit (s.var 1 = 31) &&& _ &&& _) = _ by
      rw [v0, show bit (_ = 168) = 0 by decide, Nat.zero_and, Nat.zero_and, Nat.zero_and]) ?_
  · refine q_then (v := bit (s.var 0 = 136) &&& bit (s.var 1 = 31)) rfl (by rw [v0, v1]; decide) ?_
    rw [← stream_256, hO]
    exact two' _ fun e => by cases e
  all_goals refine q_else (show some (bit (s.var 0 = 136) &&& bit (s.var 1 = 31)) = _ by rw [v0, v1]; decide) ?_
  · refine q_then (v := bit (s.var 0 = 136) &&& bit (s.var 1 = 6)) rfl (by rw [v0, v1]; decide) ?_
    exact three 0 (.inl ⟨rfl, rfl⟩)
  · refine q_else (show some (bit (s.var 0 = 136) &&& bit (s.var 1 = 6)) = _ by rw [v0, v1]; decide) ?_
    refine q_then (v := bit (s.var 0 = 72) &&& bit (s.var 1 = 6)) rfl (by rw [v0, v1]; decide) ?_
    exact three 1 (.inr ⟨rfl, rfl⟩)
theorem old_sha {r d : Nat} (y a b : Vec) (h : Pairs r d (a.size + b.size)) (hy : y.size < 2 ^ 64) (tr : Events) :
    ∃ t w, (exec (askO O) keepAll KCode.kem_sha.body (KCode.kem_sha.head.frame [r, d] [y, a, b])).run.run tr = (some t, tr ++ w) ∧
      noLeak w = [] ∧ (t.arr 0).toList = Kem.sha r d y.size (a.toList ++ b.toList) := by
  have k := KCode.kem_sha.spec O r d y a b (by unfold Pairs at h; omega) (by unfold Pairs at h; omega) hy []
  have e : St.of (KCode.kem_sha.head.frameV [r, d]) (KCode.kem_sha.head.frameA [y, a, b]) = KCode.kem_sha.head.frame [r, d] [y, a, b] := rfl
  have f := full_append O KCode.kem_sha.body (KCode.kem_sha.head.frame [r, d] [y, a, b]) tr
  unfold wp at k
  rw [e, show ([] : Events) = noLeak [] from rfl, den_eq_full] at k
  rcases hx : full O KCode.kem_sha.body (KCode.kem_sha.head.frame [r, d] [y, a, b]) [] with ⟨_ | t, u⟩ <;> rw [hx] at k f
  · exact k.elim
  · obtain ⟨d1, _, -, d2, -⟩ := k
    refine ⟨t, u, f, d1, ?_⟩
    rw [← d2]
    rcases t with ⟨v, ⟨_ | ⟨x, l⟩⟩⟩ <;> rfl
end Threshold.Lang.Marks
