import Rime.Counted.Proof.Answers.FlatTrack
import Rime.Counted.Proof.Bytes.Sort
import Rime.Counted.Proof.Laws.Cell
import Rime.Counted.Proof.Library.Programs.LawPiece
import Rime.Counted.Proof.Library.Programs.LawValue
open Cost Cost.Tight Rime.Counted.Strings Rime.Encoding Rime.Whole
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 2000
namespace Rime.Counted.Answers
open Classical Function Common Rime.Keygen
open Rime
open Common (Bytes Out Prog call each unif)
open Rime.Counted.Library.Programs (Returns Twin worth worth_bind worth_map worth_each same_of_mean)
open Rime.Shake (Hash Ans)
open Rime.Whole (stream)

section
variable {I Q α β γ σ Q' Z : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}
theorem twin_map {p p' : Prog (Q' ⊕ Z) (Two R' V) β} (h : Twin p p') (f : β → γ) : Twin (f <$> p) (f <$> p') :=
  h.imp (congrArg _) fun e F => let ⟨a, u, v⟩ := e F; ⟨f a, u.map f, v.map f⟩
theorem host_same (ν : (z : Z) → PMF (V z)) {h h' : (z : Q) → σ → Prog (Q' ⊕ Z) (Two R' V) (R z × σ)} (H : ∀ z s, Twin (h z s) (h' z s))
    (f : Prog (Q' ⊕ Z) (Two R' V) (I × σ)) (l : α → σ → Prog (Q' ⊕ Z) (Two R' V) γ) (B : I → Prog Q R α) :
    Quantum.Same (aside ν (f >>= fun y => (B y.1).serve h y.2 >>= fun r => l r.1 r.2)) (aside ν (f >>= fun y => (B y.1).serve h' y.2 >>= fun r => l r.1 r.2)) := by
  refine same_of_mean fun τ g φ s => mean_bind (fun y T s m => ?_) _ _ s fun _ _ m => by cases m
  generalize B y.1 = p, y.2 = t
  induction p generalizing t T s with
  | ret a => rfl
  | draw l k ih => exact (mean_draw ..).trans ((congrArg _ (funext fun b => ih b T s m t)).trans (mean_draw ..).symm)
  | ask x k ih =>
    rw [Prog.serve, Prog.serve]
    refine (congrArg (mean _ g φ · T s) (bind_bind _ _ _)).trans (Eq.trans ?_ (congrArg (mean _ g φ · T s) (bind_bind _ _ _)).symm)
    refine (mean_bind (fun (r : R x × σ) T s m => ih r.1 T s m r.2) _ T s m).trans ?_
    rcases H x t with e | e
    · rw [e]; rfl
    · exact mean_value (fun F _ => (e F).imp fun a c => ⟨c.1.value, c.2.value⟩) _ m
theorem via_bind' {Q₁ : Type} {R₁ : Q₁ → Type} (g : (x : Q₁) → Prog Q R (R₁ x)) (k : β → Prog Q₁ R₁ γ) : ∀ p : Prog Q₁ R₁ β, (p.bind k).via g = (p.via g).bind fun a => (k a).via g
  | .ret _ => rfl | .draw _ f => congrArg _ (funext fun v => via_bind' g k (f v))
  | .ask x f => (congrArg _ (funext fun v => via_bind' g k (f v))).trans (bind_bind ..).symm
theorem via_each' {Q₁ : Type} {R₁ : Q₁ → Type} (g : (x : Q₁) → Prog Q R (R₁ x)) : ∀ {n : ℕ} (f : Fin n → Prog Q₁ R₁ β), (each n f).via g = each n fun i => (f i).via g
  | 0, _ => rfl
  | n + 1, f => (via_bind' g _ (f 0)).trans (congrArg _ (funext fun a => (via_map' g _ _).trans (congrArg _ (via_each' g fun i => f i.succ))))
end
variable {x : Caps} {I' Q' α' : Type} {R' : Q' → Type}
theorem flat_same (X : Chain x I' R' α') [Merges x X.V] (lay) {ans ans' : X.σ × Wide.Patch → (z : Shake.Hash) → Low x R' (Ans x.L z)}
    (H : ∀ t z, Twin (ans t z) (ans' t z)) (D z) : Quantum.Same ((flat' x X lay ans).run D z) ((flat' x X lay ans').run D z) :=
  host_same (Piece.law x.L) (h := (flat' x X lay ans).host) (h' := (flat' x X lay ans').host)
    (fun | .inl z, s => twin_map (H s z) _ | .inr _, _ => .inl rfl) _ _ D

def mix {n : ℕ} (k : ℕ) (c o : B n) : B n := fun i => if i.val < k then c i else o i
def ahead {n : ℕ} (l : Bytes) (o : B n) : B n := fun i => l.getD i (o i)
section
variable (h : x.ρ ∈ Rime.rows)
include h
theorem fill_self {z : Ora x.T} (n : ∀ rho, z ≠ .a rho) (c : B x.L) : x.C.fill z (x.C.reading (stream c) z) c = c := by
  have S := sound h
  have m : c ∈ (unif (B x.C.L)).support := PMF.mem_support_uniformOfFintype c
  rw [← S.law z n] at m
  obtain ⟨a, -, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m
  obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 m
  exact (congrArg (x.C.fill z · _) (S.fill z a r n)).trans (Laws.fill_fill x z a a r)
theorem fill_read {z : Ora x.T} (n : ∀ rho, z ≠ .a rho) (c o : B x.L) {k : ℕ} (e : ∀ a, (x.C.packing z a).length = k) :
    x.C.fill z (x.C.reading (stream c) z) o = mix k c o := funext fun i => by
  have := congrFun (fill_self h n c) i
  have l := e (x.C.reading (stream c) z)
  simp only [Whole.Coding.fill, List.getD_eq_getElem?_getD, mix] at this ⊢
  split_ifs with u
  · rw [← this, List.getElem?_eq_getElem (by omega)]; rfl
  · rw [List.getElem?_eq_none (by omega)]; rfl
end
theorem len_coin (a b c r) : (x.C.packing (.h (.coin a b c)) r).length = 64 := bytes_length (n := 64) r
theorem len_dealt (a b c d r) : (x.C.packing (.h (.dealDigest a b c d)) r).length = 64 := bytes_length (n := 64) r
theorem len_piece (a b c r) : (x.C.packing (.h (.pieceKey a b c)) r).length = 32 := bytes_length (n := 32) r
theorem len_rho (a b r) : (x.C.packing (.h (.rho a b)) r).length = 96 := by
  simp only [Whole.Coding.packing, Whole.packPt, List.length_append, bytes_length]
theorem len_image (a j c r) : (x.C.packing (.h (.image a j c)) r).length = 64 + 4416 * (dealtBy j).length := by
  simp only [Whole.Coding.packing, Whole.packPt, List.length_append, bytes_length, Encoding.flat_len _ 4416 wide_len, List.length_ofFn]
theorem len_cm (a j c r) : (x.C.packing (.s (.commit a j c)) r).length = 64 + 192 * bits 1 * x.ρ.K := by
  change (packMasked (W := x.W) (.commit a j c) r).length = _
  simp only [packMasked, List.length_append, bytes_length, wraps, Encoding.flat_len _ _ Whole.wrap_len, List.length_ofFn]
theorem stream_mix {n k j : ℕ} (c o : B n) : stream (mix k c o) j = if j < k then stream c j else stream o j := by
  unfold stream mix; split_ifs <;> rfl
theorem cut_mix {n : ℕ} (c o : B n) : (stream (mix 64 c o)).cut 0 64 = (stream c).cut 0 64 := funext fun i => by
  have := i.2; simp only [Stream.cut, stream_mix]; rw [if_pos (by omega)]
theorem field_mix {n a b i : ℕ} (c o : B n) (h : 64 ≤ a) : (stream (mix 64 c o)).field a b i = (stream o).field a b i := by
  simp only [Stream.field, stream_mix]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
theorem read_pad {V j si} (c o : B x.L) : x.C.reading (stream (mix 64 c o)) (.h (.image V j si)) =
    ((stream c).cut 0 64, fun k : Fin (dealtBy j).length => (stream o).wide (64 + 4416 * k)) := by
  refine Prod.ext (cut_mix ..) (funext fun k => funext fun i => ?_)
  change (stream (mix 64 c o)).wide (64 + 4416 * k) i = (stream o).wide (64 + 4416 * k) i
  simp only [Stream.wide, field_mix c o (Nat.le_add_right 64 _)]
theorem read_cm {g j sd} (c o : B x.L) : x.C.reading (stream (mix 64 c o)) (.s (.commit g j sd)) =
    ((stream c).cut 0 64, fun k : Fin x.ρ.K => (stream o).wrap 1 (64 + 192 * bits 1 * k)) := by
  refine Prod.ext (cut_mix ..) (funext fun k => funext fun i => ?_)
  change (stream (mix 64 c o)).wrap 1 (64 + 192 * bits 1 * k) i = (stream o).wrap 1 (64 + 192 * bits 1 * k) i
  simp only [Stream.wrap, field_mix c o (Nat.le_add_right 64 _)]

variable {F : (p : Piece) → p.Ans x.L} {up : Bool} {s : Seen x} {below : Bytes → Low x R' Out} {y : Bytes}
variable (F) in
abbrev Fills (up : Bool) (s : Seen x) (below : Bytes → Low x R' Out) (y : Bytes) (b : B x.L) : Prop := Returns (fun _ _ => False) F (fatOf up s below y) b
theorem worth_ora {spare : Bool} {z : Ora x.T} (n : ∀ rho, z ≠ .a rho) (e : x.C.sort (x.C.code z) = z) (u : spare → ∃ p, z = .h p) :
    worth F (oraWay x spare z) = some (x.C.reading (stream (F (.str (x.C.code z)))) z) := by
  cases z with
  | a => exact absurd rfl (n _)
  | h p => rw [oraWay, if_neg (by simp), if_pos e]; rfl
  | s p => rw [oraWay, if_neg (fun c => by obtain ⟨_, q⟩ := u c.1; cases q), if_pos e]; rfl; all_goals (intro _ e; cases e)
  | f p => rw [oraWay, if_neg (fun c => by obtain ⟨_, q⟩ := u c.1; cases q), if_pos e]; rfl; all_goals (intro _ e; cases e)
theorem worth_sorted {spare : Bool} {z : Ora x.T} (hz : x.C.sort y = z) (u : spare → ∃ p, z = .h p) :
    worth F (oraWay x spare z) = some (x.C.reading (stream (F (.str y))) z) := by
  have c : x.C.code z = y := hz ▸ Laws.code_sort x y
  rw [worth_ora (hz ▸ Laws.sort_ne x y) (by rw [c, hz]) u, c]
theorem fills_of {z : Ora x.T} (hz : x.C.sort y = z) {p : Own x z.Ans} {a b} (e : hostOf up s below z = own p) (w : worth F p = some a)
    (v : x.C.fill z a (F (.str y)) = b) : Fills F up s below y b := by
  subst hz v
  exact .own (by rw [e]; exact (Returns.side w).map _)
theorem worth_call {α Z : Type} {V : Z → Type} {g : (z : Z) → Own x (V z)} {z : Z} {a} {k : V z → Prog Z V α} (w : worth F (g z) = some a) :
    worth F ((Prog.ask z k).via g) = worth F ((k a).via g) := (worth_bind ..).trans (by rw [w]; rfl)
abbrev lvOf (up : Bool) : ℕ := if up then 13 else 10
theorem lv_le {k : ℕ} (h : k ≤ 10) : k ≤ lvOf up := by cases up <;> simp [lvOf] <;> omega
theorem lv_up {k : ℕ} (h : 10 < k) (h' : k ≤ 13) : k ≤ lvOf up ↔ up := by cases up <;> simp [lvOf] <;> omega
theorem fills_h {p : Point x.G} (hz : x.C.sort y = .h p) {q : Keygen.Low x.T p.Ans} {a b} (e : ask (G := x.G) x.U x.dl (lvOf up) (s.d.box x.T) (.h p) = q)
    (w : worth F (q.via (boxWay x up)) = some a) (v : x.C.fill (.h p) a (F (.str y)) = b) : Fills F up s below y b := fills_of hz rfl (e ▸ w) v
def coinDigs (F : (p : Piece) → p.Ans x.L) (s : Seen x) (c : Party x.G → Key) (j : Party x.G) : Dig :=
  if Honest j then 0 else (stream (F (.str (x.C.code (.h (.coin (s.d.pid.getD 0) j (c j))))))).cut 0 64
def Agree (c cs : Party x.G → Key) (d ds : Party x.G → Dig) : Prop := ∀ j, if Honest j then j ≠ x.G.W.h → c j = cs j else d j = ds j
variable (h : x.ρ ∈ Rime.rows)
include h
theorem fills_coin {pid c} (hz : x.C.sort y = .h (.coin pid x.W.h c)) (e : s.d.toss.map (·.1) = some c) :
    Fills F up s below y (mix 64 (F (.long (shownKey 2 pid 0 []))) (F (.str y))) :=
  fills_h hz (q := Keygen.cell (.coinDig pid)) ((if_pos ⟨lv_le (by decide), rfl, e⟩)) rfl
    (fill_read h (by intro _ e; cases e) _ _ (len_coin _ _ _))
theorem fills_rho {V c k V' cs ds} (hz : x.C.sort y = .h (.rho V c)) (e : s.d.toss = some (k, V', cs, ds)) (hc : c x.W.h = k) (hv : ¬ (up ∧ V = V')) :
    Fills F up s below y (mix 96 (F (.long (shownKey 3 V 0 (flat (List.ofFn (update c x.W.h 0)))))) (F (.str y))) :=
  fills_h hz (q := Keygen.cell (.rho V (update c x.W.h 0))) ((by
    simp only [ask, Keygen.read, Data.box, e]; rw [if_pos ⟨lv_le (by decide), hc⟩, if_neg (by rwa [lv_up (by decide) (by decide)])])) rfl
    (fill_read h (by intro _ e; cases e) _ _ (len_rho _ _))
theorem worth_rho {V c k cs ds} (e : s.d.toss = some (k, V, cs, ds)) (hc : c x.W.h = k) :
    worth F ((ask (G := x.G) x.U x.dl 13 (s.d.box x.T) (.h (.rho V c))).via (boxWay x true)) = worth F (Prog.via (boxWay x true)
      (if Agree c cs (coinDigs F s c) ds then pure (s.d.rho₀, s.d.sid₀) else Keygen.cell (.toss (fun j => if Honest j ∧ j ≠ x.G.W.h then c j else 0) (coinDigs F s c)))) := by
  simp only [ask, Keygen.read, Data.box, e]; rw [if_pos ⟨by decide, hc⟩, if_pos ⟨by decide, trivial⟩]
  refine (congrArg _ (via_bind' ..)).trans ((worth_bind ..).trans ?_)
  rw [via_each', worth_each (v := coinDigs F s c) fun j => ?_]
  · exact congrArg (fun p => worth F (Prog.via (boxWay x true) p)) (by unfold Agree; congr)
  unfold coinDigs; split_ifs; rfl
  refine (worth_call (g := boxWay x true) (z := .inl (.h (.coin (s.d.pid.getD 0) j (c j)))) (worth_ora (by intro _ e; cases e) (sort_code h (z := .h (.coin (s.d.pid.getD 0) j (c j))) ⟨trivial, ?_⟩) fun _ => ⟨_, rfl⟩)).trans rfl
  change (Encoding.frame "rime/masked-65/dkg/coin" _).length < _
  rw [frame_eq, List.length_append, padded_len (by decide)]
  simp [le64_length, bytes_length, le16]
theorem fills_hit {V c k cs ds} (hz : x.C.sort y = .h (.rho V c)) (e : s.d.toss = some (k, V, cs, ds)) (hc : c x.W.h = k) (m : Agree c cs (coinDigs F s c) ds) :
    Fills F true s below y (ahead (s.d.rho₀.bytes ++ s.d.sid₀.bytes) (F (.str y))) :=
  fills_of hz rfl ((worth_rho h e hc).trans (by rw [if_pos m]; rfl)) rfl
theorem fills_toss {V c k cs ds} (hz : x.C.sort y = .h (.rho V c)) (e : s.d.toss = some (k, V, cs, ds)) (hc : c x.W.h = k) (m : ¬ Agree c cs (coinDigs F s c) ds) :
    Fills F true s below y (mix 96 (F (.long (shownKey 6 0 0 (flat (List.ofFn fun j => if Honest j ∧ j ≠ x.G.W.h then c j else 0) ++
      digs (List.ofFn (coinDigs F s c)))))) (F (.str y))) :=
  fills_of hz rfl ((worth_rho h e hc).trans (by rw [if_neg m]; rfl)) (fill_read h (by intro _ e; cases e) _ _ (len_rho _ _))
theorem fills_dealt {pid j l m} (hz : x.C.sort y = .h (.dealDigest pid x.dl j l)) (e : (l[slot (G := x.G) x.U x.dl j]?).bind (Keygen.named (s.d.box x.T)) = some m)
    (c : x.U ∈ sent (G := x.G) x.dl j) (c' : l.length = (sent (G := x.G) x.dl j).length) :
    Fills F up s below y (mix 64 (F (.long (shownKey 4 pid (8 * m + j) (flat (l.set (slot (G := x.G) x.U x.dl j) 0))))) (F (.str y))) :=
  fills_h hz (q := Keygen.cell (.dealt m pid j (l.set (slot (G := x.G) x.U x.dl j) 0))) ((by
    simp only [ask, Keygen.read, e]; exact if_pos ⟨lv_le (by decide), trivial, c, c'⟩)) rfl (fill_read h (by intro _ e; cases e) _ _ (len_dealt _ _ _ _))
theorem fills_piece {k sid m} (hz : x.C.sort y = .h (.pieceKey k sid x.U)) (e : Keygen.named (s.d.box x.T) k = some m) :
    Fills F up s below y (mix 32 (F (.long (shownKey 5 sid m []))) (F (.str y))) :=
  fills_h hz (q := Keygen.cell (.pieceKey m sid)) ((by
    simp only [ask, Keygen.read, e]; exact if_pos ⟨lv_le (by decide), trivial⟩)) rfl (fill_read h (by intro _ e; cases e) _ _ (len_piece _ _ _))
theorem fills_image {V si z} (hz : x.C.sort y = .h (.image V x.dl si)) (e : s.d.image = some z) (c : s.d.si = some si) :
    Fills F up s below y (if V = z.1 then ahead (imageBytes x z) (F (.str y))
      else mix (64 + 4416 * (dealtBy (G := x.G) x.dl).length) (F (.long (shownKey 8 V x.dl []))) (F (.str y))) := by
  obtain ⟨V', ims, di, w⟩ := z
  have q : ask (G := x.G) x.U x.dl (lvOf up) (s.d.box x.T) (.h (.image V x.dl si)) = if V = V' then
      pure (di, fun n : Fin (dealtBy (G := x.G) x.dl).length => Wide.xor (w.getD n 0) ((ims.map Wide.of).getD n 0)) else Keygen.cell (G := x.G) (.image V x.dl) := by
    simp only [ask, Keygen.read, Data.box, e]; exact if_pos ⟨lv_le (by decide), trivial, c⟩
  split_ifs with u
  · exact fills_h hz (q.trans (if_pos u)) rfl rfl
  · exact fills_h hz (q := Keygen.cell (G := x.G) (.image V x.dl)) (q.trans (if_neg u)) rfl (fill_read h (by intro _ e; cases e) _ _ (len_image _ _ _))
theorem fills_pad {V j si} (hz : x.C.sort y = .h (.image V j si)) (c : ¬ (j = x.dl ∧ s.d.image ≠ none ∧ s.d.si = some si)) :
    Fills F true s below y (mix (64 + 4416 * (dealtBy j).length) (mix 64 (F (.str y)) (F (.long (shownKey 7 V j ((stream (F (.str y))).cut 0 64).bytes)))) (F (.str y))) := by
  have q : ask (G := x.G) x.U x.dl 13 (s.d.box x.T) (.h (.image V j si)) = readImage 13 V j si := by
    simp only [ask, Keygen.read, Data.box]; split
    · rename_i e; exact if_neg fun u => c ⟨u.2.1, by rw [e]; nofun, u.2.2⟩
    · rfl
  refine fills_h hz (a := ((stream (F (.str y))).cut 0 64, fun k => (stream (F (.long (shownKey 7 V j ((stream (F (.str y))).cut 0 64).bytes)))).wide (64 + 4416 * k)))
    (q.trans (if_pos (by decide)))
    ((worth_call (g := boxWay x true) (z := .inl (.h (.image V j si))) (worth_sorted hz fun _ => ⟨_, rfl⟩)).trans rfl) ?_
  exact (congrArg (x.C.fill _ · _) (read_pad (V := V) (si := si) ..).symm).trans (fill_read h (by intro _ e; cases e) _ _ (len_image _ _ _))
theorem fills_cm {g i sd} (hz : x.C.sort y = .s (.commit g i sd)) : Fills F true s below y ((s.cells ((g, i), sd)).elim
    (mix (64 + 192 * bits 1 * x.ρ.K) (mix 64 (F (.str y)) (F (.long (shownKey 9 g i ((stream (F (.str y))).cut 0 64).bytes)))) (F (.str y)))
    fun a => ahead (packMasked (W := x.W) (.commit g i sd) a) (F (.str y))) := by
  cases e : s.cells ((g, i), sd) with
  | some a => exact fills_of hz (a := a) rfl (by simp only [Share.reads, e]; rfl) rfl
  | none =>
    refine fills_of hz rfl (a := ((stream (F (.str y))).cut 0 64, fun j => (stream (F (.long (shownKey 9 g i ((stream (F (.str y))).cut 0 64).bytes)))).wrap 1 (64 + 192 * bits 1 * j)))
      (by simp only [Share.reads, e]; exact (worth_call (g := sideWay x) (z := .s (.commit g i sd)) (worth_sorted (spare := false) hz nofun)).trans rfl) ?_
    exact (congrArg (x.C.fill _ · _) (read_cm (g := g) (j := i) (sd := sd) ..).symm).trans (fill_read h (by intro _ e; cases e) _ _ (len_cm _ _ _))
omit h in
theorem fills_set {a} (hz : x.C.sort y = .f y) (e : s.set y = some a) : Fills F true s below y (ahead (B.bytes a) (F (.str y))) :=
  fills_of hz (p := pure a) (by simp only [hostOf, Core.read, e]; rfl) rfl rfl
omit h in
theorem fat_below (hz : x.C.sort y = .f y) (e : s.set y = none) (g : s.g = none) :
    fatOf true s below y = .ask (.inr (.str y)) fun o => (fun r => ahead (B.bytes r) o) <$> below y := by
  rw [fatOf, hz]; simp only [hostOf, Core.read, Core.base, e, g, if_true]
  exact congrArg _ (funext fun o => congrArg _ (Sim.bind_ret _))
structure Usual (up : Bool) (s : Seen x) (below : Bytes → Low x R' Out) (z : Ora x.T) : Prop where
  coin : ∀ pid c, z = .h (.coin pid x.W.h c) → s.d.toss.map (·.1) ≠ some c
  rho : ∀ V c, z = .h (.rho V c) → s.d.toss.map (·.1) ≠ some (c x.W.h)
  dealt : ∀ pid j l, z = .h (.dealDigest pid x.dl j l) → x.U ∈ sent (G := x.G) x.dl j → l.length = (sent (G := x.G) x.dl j).length →
    (l[slot (G := x.G) x.U x.dl j]?).bind (Keygen.named (s.d.box x.T)) = none
  piece : ∀ k sid, z = .h (.pieceKey k sid x.U) → Keygen.named (s.d.box x.T) k = none
  image : ∀ V j si, z = .h (.image V j si) → ¬ up ∧ ¬ (j = x.dl ∧ s.d.image ≠ none ∧ s.d.si = some si)
  cm : up → ∀ g i sd, z ≠ .s (.commit g i sd)
  fips : up → ∀ y, z = .f y → s.g = none ∧ s.set y = none ∧ below y = own (oraWay x false (.f y))
theorem fills_usual (u : Usual up s below (x.C.sort y)) : Fills F up s below y (F (.str y)) := by
  have ne := Laws.sort_ne x y
  generalize hz : x.C.sort y = z at u ne
  have fin {spare : Bool} (e : hostOf up s below z = own (oraWay x spare z)) (v : spare → ∃ p, z = .h p) : Fills F up s below y (F (.str y)) :=
    fills_of hz e (worth_sorted hz v) (fill_self h ne _)
  cases z with
  | a => exact absurd rfl (ne _)
  | f y' =>
    cases up; exact fin rfl nofun
    obtain ⟨a, b, c⟩ := u.fips rfl y' rfl
    exact fin (spare := false) (by simp only [hostOf, Core.read, Core.base, a, b, if_true, ← c]; exact Sim.bind_ret _) nofun
  | s p =>
    cases up; exact fin rfl nofun
    exact fin (spare := false) (by cases p <;> first | exact congrArg own (Sim.bind_ret _) | exact absurd rfl (u.cm rfl _ _ _)) nofun
  | h p =>
    refine fin (spare := up) (congrArg own (Eq.trans (congrArg _ (?_ : _ = Keygen.base (.h p))) (Sim.bind_ret _))) fun _ => ⟨_, rfl⟩
    cases p <;> try rfl
    case coin pid i c => exact if_neg fun ⟨_, a, b⟩ => u.coin pid c (by rw [a]) b
    case rho V c =>
      have := u.rho V c rfl
      simp only [ask, Keygen.read, Data.box] at this ⊢; split
      · rename_i e; exact if_neg fun a => this (by rw [e, ← a.2]; rfl)
      · rfl
    case dealDigest pid i j l =>
      simp only [ask, Keygen.read]; split
      · rename_i e; exact if_neg fun ⟨_, a, b, c⟩ => by subst a; rw [u.dealt pid j l rfl b c] at e; cases e
      · rfl
    case pieceKey k sid C =>
      simp only [ask, Keygen.read]; split
      · rename_i e; exact if_neg fun ⟨_, a⟩ => by subst a; rw [u.piece k sid rfl] at e; cases e
      · rfl
    case image V j si =>
      obtain ⟨a, b⟩ := u.image V j si rfl
      have r : readImage (T := x.T) (if up then 13 else 10) V j si = Keygen.base (.h (.image V j si)) := if_neg (by rw [if_neg a]; decide)
      simp only [ask, Keygen.read, Data.box]; split
      · rename_i e; exact (if_neg fun u => b ⟨u.2.1, by rw [e]; nofun, u.2.2⟩).trans r
      · exact r
theorem kem_value {r j m} (at₀ t y) (F) : Returns (fun _ _ => False) F (fat x (kemChain x r j m) at₀ t (.inr y)) (F (.str y)) := by
  rw [fat_kem]
  refine .own ?_
  conv => rhs; rw [← fill_self h (Laws.sort_ne x y) (F (.str y))]
  exact (Returns.side (worth_sorted (spare := false) rfl nofun)).map fun a => x.C.fill (x.C.sort y) a (F (.str y))
end Rime.Counted.Answers
