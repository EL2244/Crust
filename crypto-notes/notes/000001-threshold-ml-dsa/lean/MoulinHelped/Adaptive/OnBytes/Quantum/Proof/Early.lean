import MoulinHelped.Adaptive.OnBytes.Quantum.Proof.Plan
import MoulinHelped.Adaptive.OnBytes.Proof.RingClashes
/-! # A new ciphertext seldom equals an earlier one, or one on which Decaps ran -/
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Superposed.Soon
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.OnBytes.Linking (RingCaller RingFair Rg.fair Rg.sized Rg.got)
open MoulinHelped.Adaptive.OnBytes.Linking.Rg (capsule left left_snoc left_same Sound Tried)
open MoulinHelped.KemHyb (avg_list_sum)
open Shared.Gauss.Tool.Hyb (avg_add avg_mono ind_le)
open scoped ENNReal
variable {G : Setup} (k : Kit G) (c : ℝ≥0∞)

/-- The places that are left. -/
def room (l : List (Capsule G)) : ℕ := ∑ p ∈ k.pairs, left k l p
def pot (s : Ring G) (n : ℕ) : ℝ≥0∞ := indB (decide ¬ Sound s) + room k s.made * ((s.made.length + room k s.made + s.tried.length + n : ℕ) * c)
def Rare : Prop := ∀ d y, avg (unif MoulinMajority.Coins) (fun m => indB (decide (y = (k.K.enc (k.K.gen d).1 m).1))) ≤ c
variable {k c}
theorem rare_of {c s : ℝ} (h : Spread k.K c s) : Rare k (.ofReal c) := fun d y => by
  have e := (h d).1 y
  simp only [Quantum.Textbook.pr] at e
  rw [← ENNReal.ofReal_toReal (a := avg _ _) (ne_top_of_le_ne_top ENNReal.one_ne_top ((avg_mono _ fun _ => ind_le _).trans_eq (avg_const ..)))]
  refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le (congrArg _ ?_) e)
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
  refine tsum_congr fun m => ?_
  by_cases q : y = (k.K.enc (k.K.gen d).1 m).1
  · simp [indB, q]
  · simp [indB, q, Ne.symm q]
theorem room_snoc {s : Ring G} {g h : Party G} (may : s.May k g h) (m : MoulinMajority.Coins) :
    room k s.made = room k (s.made ++ [capsule k s.seeds g h m]) + 1 := by
  simp only [room, left_snoc may m, sum_add_distrib]
  rw [sum_ite_eq', if_pos may.1]
theorem fresh_le (r : Rare k c) (s : Ring G) (g h : Party G) :
    avg (unif MoulinMajority.Coins) (fun m => indB (decide ¬ Sound { s with made := s.made ++ [capsule k s.seeds g h m] })) ≤
      indB (decide ¬ Sound s) + (s.made.length + s.tried.length : ℕ) * c := by
  let L := s.made.map (·.ct) ++ s.tried.map (·.2)
  calc _ ≤ avg (unif MoulinMajority.Coins) (fun m => indB (decide ¬ Sound s) +
        (L.map fun y => indB (decide (y = (k.K.enc (k.K.gen (s.seeds h)).1 m).1))).sum) := avg_mono _ fun m => by
          by_cases n : Sound s
          · by_cases u : (k.K.enc (k.K.gen (s.seeds h)).1 m).1 ∈ L
            · refine (ind_le _).trans (le_add_left (le_of_eq_of_le ?_ (List.le_sum_of_mem (List.mem_map.2 ⟨_, u, rfl⟩))))
              simp [indB]
            · have : Sound { s with made := s.made ++ [capsule k s.seeds g h m] } := by
                refine ⟨?_, ?_⟩
                · show ((s.made ++ [capsule k s.seeds g h m]).map (·.ct)).Nodup
                  rw [List.map_append]
                  refine List.nodup_append.2 ⟨n.1, List.nodup_singleton _, fun a ma b mb e => u (List.mem_append_left _ ?_)⟩
                  have q : a = (k.K.enc (k.K.gen (s.seeds h)).1 m).1 := e.trans (List.mem_singleton.1 mb)
                  exact q ▸ ma
                · rintro ⟨x, mx, t⟩
                  rcases List.mem_append.1 mx with mx | mx
                  · exact n.2 ⟨x, mx, t⟩
                  · obtain rfl := List.mem_singleton.1 mx
                    exact u (List.mem_append_right _ (List.mem_map.2 ⟨_, t, rfl⟩))
              rw [decide_eq_false (not_not.2 this)]; exact zero_le
          · exact (ind_le _).trans (le_add_right (by simp [n, indB]))
    _ ≤ _ := by
      rw [avg_add, avg_const, avg_list_sum]
      refine add_le_add le_rfl ((List.sum_le_card_nsmul _ c fun x m => ?_).trans_eq (by simp [L]))
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 m
      exact r _ y
theorem pot_enc (r : Rare k c) {s : Ring G} {g h : Party G} (may : s.May k g h) (n : ℕ) :
    avg (unif MoulinMajority.Coins) (fun m => pot k c { s with made := s.made ++ [capsule k s.seeds g h m] } n) ≤ pot k c s n := by
  have e (m) : room k (s.made ++ [capsule k s.seeds g h m]) = room k (s.made ++ [capsule k s.seeds g h 0]) :=
    sum_congr rfl fun p _ => left_same m 0 p
  simp only [pot, e, List.length_append, List.length_singleton]
  rw [avg_add, avg_const, room_snoc may 0]
  refine (add_le_add (fresh_le r s g h) le_rfl).trans ?_
  generalize room k (s.made ++ [capsule k s.seeds g h 0]) = A
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  push_cast
  exact le_of_le_of_eq (le_self_add (b := (A + 1 + n) * c)) (by ring)
theorem pot_tried {s : Ring G} {h : Party G} {ct : Bytes} (e : s.made.findIdx? (fun c => decide (true ∧ c.host = h ∧ c.ct = ct)) = none) (n : ℕ) :
    pot k c { s with tried := s.tried ++ [(h, ct)] } n = pot k c s (n + 1) := by
  have : Sound { s with tried := s.tried ++ [(h, ct)] } ↔ Sound s := and_congr_right fun _ => not_congr (exists_congr fun x => and_congr_right fun m => by
    have := List.findIdx?_eq_none_iff.1 e x m
    simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq]
    exact or_iff_left (by simpa using this))
  simp only [pot, this, List.length_append, List.length_singleton]
  congr 4; omega
theorem pot_mono (s : Ring G) {n n' : ℕ} (l : n ≤ n') : pot k c s n ≤ pot k c s n' := by
  unfold pot; gcongr
def isTheirs : RingCall G → Bool | .theirs .. => true | _ => false
variable (r : Rare k c) (len : ∀ y m, (k.K.enc y m).1.length = 1568)
include r len
theorem step_le (T : PairPoint → Stream) (x : RingCall G) (s : Ring G) (n : ℕ) (o : Bool) (ho : o = isTheirs x)
    {l} (u : Rg.fair l x) (w : o.toNat ≤ n) (F : x.Reply × Ring G → ℝ≥0∞) (hF : ∀ r, Rg.sized x r.1 → F r ≤ pot k c r.2 (n - o.toNat)) :
    avg (fixed (V := fun _ => Stream) T (Ring.answer k true x s)) F ≤ pot k c s n := by
  subst ho
  cases x with
  | ask key y => exact (avg_pure ..).trans_le (hF _ trivial)
  | mine i y => exact (avg_pure ..).trans_le (hF _ trivial)
  | fall h => exact (avg_pure ..).trans_le (hF _ trivial)
  | theirs h ct y =>
    have one : 1 ≤ n := w
    simp only [Ring.answer, Ring.step]
    split
    · exact (avg_pure ..).trans_le ((hF _ trivial).trans (pot_mono _ (Nat.sub_le ..)))
    · next e =>
      refine (avg_pure ..).trans_le ((hF _ trivial).trans ?_)
      exact (pot_tried (by simpa using e) (n - 1)).trans_le (pot_mono _ (by omega))
  | enc g h m =>
    obtain rfl : m = none := u
    simp only [Ring.answer, Ring.step]
    split_ifs with may
    · refine le_trans ?_ (pot_enc r may n)
      refine (avg_bind ..).trans_le (avg_le_avg (p := unif MoulinMajority.Coins) fun m _ => (avg_pure ..).trans_le (hF _ ?_))
      rintro y ⟨rfl⟩; exact len ..
    · exact (avg_pure ..).trans_le (hF _ nofun)
theorem val_le (T : PairPoint → Stream) (p : Prog (RingCall G) RingCall.Reply Bool) : ∀ l (s : Ring G) n, RingFair l p →
    Law.Calls (· matches .theirs ..) p n → val (fun x (s : Ring G) => fixed (V := fun _ => Stream) T (Ring.answer k true x s))
      (fun _ s => fixed (V := fun _ => Stream) T (pure (decide ¬ Sound s)) true) p s ≤ pot k c s n := by
  induction p with
  | ret b =>
    intro l s n _ _; rw [val_ret]
    refine le_add_right ?_
    by_cases q : Sound s
    · simp [fixed_pure, q]
    · simp [fixed_pure, q, indB]
  | draw q f ih => intro l s n u w; rw [val_draw]; exact (avg_le_avg fun b m => ih b l s n (u b m) (w b m)).trans (avg_const q _).le
  | ask x f ih =>
    intro l s n u w; rw [val_ask]
    exact step_le r len T x s n _ (by cases x <;> rfl) u.1 w.1 _ fun y z => ih y.1 _ y.2 _ (u.2 _ z) (w.2 _)
omit r len
/-- The ideal ring, won if a test of its verdict fails. -/
def unsound (k : Kit G) : Game (Party G → Bytes) (RingCall.Reply (G := G)) Bool :=
  .on (V := fun _ : PairPoint => Stream) (fun _ => unif _) (Ring.first k) (Ring.answer k true) fun _ s => pure (decide ¬ Sound s)
theorem split (B : RingCaller G) : (loose k).chance B ≤ (ring k true).chance B + (unsound k).chance B := by
  have := splits _ _ _ _ (loose k) B (Bool × Ring G) (fun a s => pure (a, s)) (·.1)
    (fun y => y.1 && (!true || decide ((y.2.made.map (·.ct)).Nodup ∧ ∀ c ∈ y.2.made, (c.host, c.ct) ∉ y.2.tried))) (fun y => decide ¬ Sound y.2)
    (fun y hy => by
      by_cases q : Sound y.2
      · exact .inl (by simp only [hy, Bool.not_true, Bool.false_or, Bool.true_and, decide_eq_true_eq]; exact ⟨q.1, fun c m t => q.2 ⟨c, m, t⟩⟩)
      · exact .inr (by simpa using q))
  exact this
end MoulinHelped.Adaptive.OnBytes.Superposed.Soon
namespace MoulinHelped.Adaptive.OnBytes.Superposed
open Classical Finset Function Shared.Games Moulin.Proof Common Soon
open MoulinHelped.Adaptive.OnBytes.Linking.Rg (left Sound)
open scoped ENNReal
theorem early : Early := fun G k c s B n sp fair len calls => by
  have c0 : 0 ≤ c := ENNReal.toReal_nonneg.trans ((sp 0).1 [])
  refine (split B).trans (add_le_add le_rfl ?_)
  let d : ℝ≥0∞ := (#k.pairs * k.r : ℕ) * ((#k.pairs * k.r + n : ℕ) * .ofReal c)
  have top : d ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)
  refine le_of_le_of_eq (b := d.toReal) ?_ (by
    simp only [d, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal c0, places]; push_cast; ring)
  rw [unsound, chance_on]
  refine ENNReal.toReal_mono top ((lazy_le _ _ (pure false) (pure false) 0 d fun T => ?_).trans (by simp [lazy_pure]))
  refine le_trans ?_ le_add_self
  rw [play, fixed_bind, bind_true]
  refine (avg_bind ..).trans_le ((avg_le_avg (p := unif (Party G → Dig)) fun x _ => (avg_pure ..).trans_le ?_).trans (avg_const _ d).le)
  refine (fixed_run ..).trans_le ((val_le (rare_of sp) len T _ [] _ n (fair _) (calls _)).trans_eq ?_)
  have z : Sound ({ seeds := x } : Ring G) := ⟨List.nodup_nil, nofun⟩
  simp [pot, z, indB, room, left, d]
end MoulinHelped.Adaptive.OnBytes.Superposed
