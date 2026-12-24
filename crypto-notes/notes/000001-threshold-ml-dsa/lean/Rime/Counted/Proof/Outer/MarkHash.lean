import Rime.Counted.Proof.Bytes.Read
import Rime.Counted.Proof.Library.Run.Loop
import Rime.Counted.Proof.Long.Light
import Rime.Counted.Proof.Long.Pub
import Rime.Counted.Proof.Outer.Base
open Cost Rime.Counted.Long Rime.Counted.Strings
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
open Rime.Shake (Under Mid value up hashed)
variable {x : Caps} {E : Library} {δ : ℝ≥0∞} {φ : Fees} {v w : Val} {c c' : Code} {n n' a b k : ℕ} {α : Type}

abbrev Marking (x : Caps) := Under x.ρ x.W Bytes x.L
def onMid (x : Caps) : (z : Hash) → Marking x (Ans x.L z) := fun z => .ask (.inl (.inl (.inl z))) .ret
theorem mid_call {z : Hash} (h : (code z).size ≤ most x φ) : (midPort x φ).call (.inl (.inl z)) (.inl (pair (num 0) (code z))) :=
  ⟨_, rfl, ⟨rfl, rfl, h⟩, iff_of_true rfl rfl⟩
instance : Handles E δ (atop E (midPort x φ)) v x (onMid x) tagged (x.lam + (hashFee φ x.lam + 70) + 6) :=
  Handles.tagged (J := atop E (midPort x φ)) (e := fun z => Sum.inl (Sum.inl (Sum.inl z))) (k := fun _ r => r) (f := hashFee φ x.lam + 70) fun z hz => ⟨mid_call (hz.trans (by unfold most; omega)), by
    have := Nat.mul_le_mul_left φ.bit hz
    change hashFee φ (code z).size + 64 + 6 ≤ _
    unfold hashFee; omega, fun _ _ => id⟩
def digestAt (z : Point x.G) : Marking x Dig := (fun o : B x.L => (Whole.stream o).cut 0 64) <$> onMid x (.inr (x.C.code (.h z)))
abbrev digestCode (c : Code) : Code := .comp (headBytes 64 .snd) (.pair .id (.comp .ask (.pair (.num 0) (.pair (.num 1) c))))
def light (φ : Fees) (s m : ℕ) : ℕ := 5137739 + m + s + φ.call + (s + 3) * φ.bit
theorem digest_of [L : Lends E x φ] {z : Point x.G} {s : ℕ} (h : Ev E v (x.C.code (.h z)) (sized s) c n) (hs : s ≤ φ.β + 2 ^ 23) :
    Cost.Ex E δ (atop E (midPort x φ)) v (digestAt z) (sized 514) (digestCode c) (light φ s n) := by
  have size : (code (x.C.code (.h z))).size ≤ s := let ⟨_, _, _, h, _⟩ := h.out; h.1 ▸ h.2
  have fee := Nat.mul_le_mul_left φ.bit (size_tag (t := 1) le_rfl size)
  refine Ex.mono (ex_map (n' := 5137652) (ex_down (U := midPort x φ) (z := .inl (.inl (.inr (x.C.code (.h z)))))
    (s := s + 5) (r := fun y w => w = pair (num 0) (pair (num 1) (code y)))
    (Ev.tag 0 (Ev.tag 1 h (r' := fun y w => w = pair (num 1) (code y)) fun _ h => by rw [h.1]) fun _ h => by rw [h]) ?_) fun o u hu => ?_)
    (fun _ _ => id) ?_
  · rintro _ rfl
    exact ⟨mid_call (z := .inr _) ((size_tag le_rfl size).trans (by unfold most; omega)), by simp only [Val.size, size_small]; omega⟩
  · obtain rfl : u = code (α := B x.L) o := hu
    have l := reach_ge L.row
    have P : Ev E (pair v (code (α := B x.L) o)) (pack o.bytes) (sized 5136002) .snd 1 :=
      ev_snd (sized_num.2 ⟨rfl, by rw [size_pack, Encoding.bytes_length]; omega⟩)
    exact (head_ev (m := 64) (M := 64) P (shows_pack o) (by omega) le_rfl).as fun _ e => ⟨e, e ▸ (Witness.b_size (n := 64) _).le⟩
  · change _ + hashFee φ (pair (num 1) _).size + _ + _ + _ ≤ _
    simp only [size_small, hashFee, light, Nat.mul_comm _ φ.bit] at *; omega
theorem digest_by [Lends E x φ] [Cost.Data α] {t : α} {z : Point x.G} {g : Code} {s m : ℕ} (h : Ev E v t (sized b) c n)
    (str : Ev E (code t) (x.C.code (.h z)) (sized s) g m) (hs : s ≤ φ.β + 2 ^ 23) :
    Cost.Ex E δ (atop E (midPort x φ)) v (digestAt z) (sized 514) (digestCode (.comp g c)) (n + 1 + light φ s m) :=
  (digest_of (h.comp fun _ e => e.1 ▸ str) hs).mono (fun _ _ => id) (by unfold light; omega)
theorem entry_le {n : ℕ} [Cost.Data α] (f : Fin n → α) (j : Fin n) : (code (f j)).size ≤ (code f).size :=
  part_le (l := List.ofFn f) (List.mem_ofFn.2 ⟨j, rfl⟩)
theorem want_le [Cost.Data α] {t : α} (h : WantCode E v t b c n) : (code t).size ≤ b := let ⟨_, _, _, e, _⟩ := h.out.out; e.1 ▸ e.2
theorem params_size [Fact (x.ρ ∈ Rime.rows)] {p : Description x.G} (h : p.name.length < 256) : (code p).size ≤ 105739 := by
  have := parties_size (α := B 2592) p.keys
  change (code p.name).size + (code (α := Fin x.ρ.n → B 2592) p.keys).size + 1 ≤ _
  rw [Cost.Met.bytes_size]; omega
def described : Cost.Rep (Description x.G) := fun p w => sized 105739 p w ∧ p.name.length < 256
section
variable [L : Lends E x φ] {V d d' : Dig} {j : Party x.G}
instance {p : Description x.G} [h : Ev E v p described c n] : Ev E v p (sized 105739) c n := h.as fun _ g => g.1
instance {p : Description x.G} [h : Ev E v p described c n] : Cost.Ex E δ (atop E (midPort x φ)) v (digestAt (.description p)) (sized 514)
    (digestCode (.comp (Long.params_made x).code c)) (n + 1 + light φ 106378 5823645) :=
  digest_by (b := 105739) (h.as fun _ g => g.1) ((Long.params_made x).spec E L.row p (let ⟨_, _, _, e, _⟩ := h.out; e.2)) (by omega)
instance {f : Fin x.ρ.n → Dig} [g : Ev E v f (table (sized b)) c' n'] [h : Ev E v V (sized k) c n] :
    Cost.Ex E δ (atop E (midPort x φ)) v (digestAt (.view V 1 (List.ofFn f) [])) (sized 514)
           (digestCode (.comp (Long.view_made x).code (.pair c (stored x c')))) (n + (n' + 357) + 1 + 1 + light φ 3858 107770) :=
  digest_by (t := (V, List.ofFn f)) ((h.two (ev_stored g)).as fun _ ⟨_, _, e, p, q⟩ => ⟨by rw [e, p.1, q]; rfl, le_rfl.trans_eq (by rw [e, p.1, q])⟩)
    ((Long.view_made x).spec E V _ (by rw [List.length_ofFn]; exact rows_n L.row)) (by omega)
instance {e : SecondEntry x.G} [h : WantCode E v e b c n] : Cost.Ex E δ (atop E (midPort x φ)) v (digestAt (.entry (.two e))) (sized 514)
    (digestCode (.comp (Long.two_made x).code c)) (n + 1 + light φ 13378 170335) := digest_by h.out ((Long.two_made x).spec E e) (by omega)
theorem num_le (h : x.ρ ∈ Rime.rows) : j.val + 1 ≤ 5 := (Nat.succ_le_of_lt j.2).trans (rows_n h)
instance [h : WantCode E v (V, j.val + 1, d) b c n] : Cost.Ex E δ (atop E (midPort x φ)) v (digestAt (.round V 2 (number j) d))
    (sized 514) (digestCode (.comp (round_made x).code c)) (n + 1 + light φ 1826 23828) :=
  digest_by h.out ((round_made x).spec E V _ d (num_le L.row)) (by omega)
instance [h : WantCode E v (V, d, d') b c n] : Cost.Ex E δ (atop E (midPort x φ)) v (digestAt (.group V d d')) (sized 514)
    (digestCode (.comp (Long.group_made x).code c)) (n + 1 + light φ 2242 27960) := digest_by h.out ((Long.group_made x).spec E V d d') (by omega)
variable [A : Fact (a + 2 ^ 14 ≤ φ.β)]
instance {e : FirstEntry} [h : Ev E v e (sized a) c n] : Cost.Ex E δ (atop E (midPort x φ)) v (digestAt (.entry (.one e))) (sized 514)
    (digestCode (.comp (Long.one_made x).code c)) (n + 1 + light φ (a + 580) (631 * a)) :=
  have := want_le ⟨h⟩; have := A.out; have := L.long.2
  digest_by h (((Long.one_made x).spec E e (by omega)).mono (fun _ => sized_le (by omega)) (by omega)) (by omega)
instance {y : Box} [g : Ev E v y (sized a) c' n'] [h : WantCode E v (V, j.val + 1, y) b c n] :
    Cost.Ex E δ (atop E (midPort x φ)) v (digestAt (.certify V (number j) y)) (sized 514) (digestCode (.comp (cert_made x).code c))
           (n + 1 + light φ (a + 1230) (17 * a + 12924)) :=
  have := A.out
  digest_by h.out ((cert_made x).spec E a V _ y (num_le L.row) (want_le ⟨g⟩)) (by omega)
instance {P : Public x.G} [h : Ev E v P (sized a) c n] : Cost.Ex E δ (atop E (midPort x φ)) v (digestAt (.publicValues P)) (sized 514)
    (digestCode (.comp (Long.pub_made x).code c)) (n + 1 + light φ (a + 323200) (649 * a + 18500000)) :=
  have := want_le ⟨h⟩; have := A.out; have := L.long.2
  digest_by h (((Long.pub_made x).spec E L.row P (by omega)).mono (fun _ => sized_le (by omega)) (by omega)) (by omega)
end

section
variable {Q β : Type} {R : Q → Type} {J : Port Q R} {r : Cost.Rep β} {N : ℕ}
theorem again_sum : ∀ (k i : ℕ) (f : Fin k → Prog Q R β) (T : Fin k → ℕ) (s : Val), i + k ≤ N →
    (∀ j : Fin k, Cost.Ex E δ J (pair v (num (i + j))) (f j) r c (n + T j)) →
    Sim δ J (fun g (y : Val × ℕ) e => (∀ j : Fin k, r (g j) (y.1.snd.get (num (i + j)).path)) ∧
      (∀ j < i, y.1.snd.get (num j).path = s.get (num j).path) ∧ y.2 + e ≤ k * (n + 4 * N.size + 28) + 1 + ∑ j, T j)
      (each k f) (Cost.again (run E (Cost.round (eachBody c))) k (pair (pair v (num i)) s))
  | 0, i, f, T, s, _, _ => .ret ⟨fun j => j.elim0, fun _ _ => rfl, by simp⟩
  | k + 1, i, f, T, s, hk, h => by
    rw [Cost.again, run_eachBody]
    refine Sim.bind ((h 0).out.right' _) ?_
    rintro a _ g ⟨y, ⟨h1, h2⟩, rfl⟩
    change Sim _ _ _ _ (Prog.bind (if num 1 = num 0 then _ else _) _)
    rw [if_neg (by simp)]
    refine ((again_sum k (i + 1) (fun j => f j.succ) (fun j => T j.succ) (s.put (num i).path y.1) (by omega) fun j => by
      rw [Nat.add_right_comm]; exact h j.succ).maps _ _).mono ?_
    rintro _ _ g' ⟨a', z, ⟨h3, h4, h5⟩, rfl, rfl⟩
    have := Nat.size_le_size (show i ≤ N by omega); have := Nat.size_le_size (show k + 1 ≤ N by omega)
    refine ⟨fun j => ?_, fun j hj => ?_, by simp only [Nat.succ_mul, Fin.sum_univ_succ] at *; omega⟩
    · refine Fin.cases ?_ (fun j => ?_) j
      · change r a (z.1.snd.get (num i).path); rw [h4 i (by omega), get_put, if_pos rfl]; exact h1
      · have := h3 j; rwa [Nat.add_right_comm] at this
    · change z.1.snd.get _ = _; rw [h4 j (by omega), get_put, if_neg (by simp; omega)]
theorem sum_le [Cost.Data α] : ∀ {k : ℕ} (e : Fin k → α), ∑ j, (code (e j)).size ≤ (code e).size
  | 0, _ => Nat.zero_le _
  | k + 1, e => by
    have := sum_le fun j : Fin k => e j.succ
    change _ ≤ (code (List.ofFn e)).size
    rw [List.ofFn_succ, Fin.sum_univ_succ]
    change _ ≤ _ + (code fun j : Fin k => e j.succ).size + 1; omega
theorem ex_parties [F : Fact (x.ρ ∈ Rime.rows)] [Cost.Data α] {f : Fin x.ρ.n → Prog Q R β} (e : Fin x.ρ.n → α) (t : ℕ) (he : (code e).size ≤ a)
    (h : ∀ j : Fin x.ρ.n, Cost.Ex E δ J (pair v (code j)) (f j) r c (n + t * (code (e j)).size)) :
    Cost.Ex E δ J v (each x.ρ.n f) (table r) (Cost.times (cst 3 x.ρ.n) (.num 0) (eachBody c)) (5 * n + t * a + 216) := by
  obtain ⟨_, m, g1, ⟨rfl, g2⟩, g3⟩ := (inferInstance : Cost.Up E v x.ρ.n 5 _ _).ev.out
  have := Nat.mul_le_mul_left t ((sum_le e).trans he)
  rw [Finset.mul_sum] at this
  refine ⟨?_⟩
  simp only [run, g1]
  change Sim _ _ _ _ (Prog.bind (Prog.bind (Cost.again (run E (Cost.round (eachBody c))) x.ρ.n (pair (pair v (num 0)) (num 0))) _) _)
  refine ((again_sum (r := r) (N := 5) (n := n) _ 0 f _ (num 0) (by omega) fun j => by rw [Nat.zero_add]; exact h j).right' _).right _ ?_
  rintro g _ e ⟨y, ⟨h1, -, h2⟩, rfl⟩
  have := Nat.mul_le_mul_right (n + 4 * Nat.size 5 + 28) g2
  exact ⟨fun j => by have := h1 j; rwa [Nat.zero_add] at this, by simp only [size_small] at *; omega⟩
theorem mapM_each : ∀ (k : ℕ) (f : Fin k → Prog Q R β), (List.finRange k).mapM f = List.ofFn <$> each k f
  | 0, _ => rfl
  | k + 1, f => by
    rw [List.finRange_succ, List.mapM_cons, List.mapM_map, each, show f ∘ Fin.succ = fun i => f i.succ from rfl, mapM_each k]
    simp [List.ofFn_succ]
end

theorem value_entries (es : Party x.G → Entry x.G) : ∀ (l : List (Party x.G)) (k : List Dig → Y x.T Dig),
    (value x.C (l.mapM (fun j => H (.entry (es j))) >>= k)).via (onMid x) =
      l.mapM (fun j => digestAt (.entry (es j))) >>= fun ds => (value x.C (k ds)).via (onMid x)
  | [], k => by simp only [List.mapM_nil, pure_bind]
  | j :: l, k => by
    simp only [List.mapM_cons, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
    exact congrArg _ (funext fun o => value_entries es l _)
theorem value_view (p : Description x.G) (es : Party x.G → Entry x.G) : (value x.C (do view (← H (.description p)) 1 es)).via (onMid x) =
    digestAt (.description p) >>= fun pid => each x.ρ.n (fun j => digestAt (.entry (es j))) >>= fun ds => digestAt (.view pid 1 (List.ofFn ds) []) :=
  congrArg _ (funext fun o => (value_entries es _ _).trans ((congrArg (· >>= _) (mapM_each _ _)).trans (bind_bind _ _ _)))
theorem value_round (V : Dig) (j : Party x.G) (m : SecondEntry x.G) : (value x.C (Shake.roundDigest V j m)).via (onMid x) =
    digestAt (.entry (.two m)) >>= fun d => digestAt (.round V 2 (number j) d) := rfl
end Rime.Counted.Outer
