import Moulin.Counted.Absorb.Find
import Moulin.Counted.Stream.Calls
import Moulin.Counted.Stream.LazyOps
import Moulin.Counted.Stream.Zip
import MoulinMajority.Counted.Forgery
open Cost Cost.Circuit.Lazy
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.checkSynthOrder false
namespace MoulinMajority.Counted.Forgery.Ans
open Cost.Val Cost.Circuit Cost.Circuit.Ab' Cost.Circuit.Lazy
variable {L : Lent} {a g : ℕ} {A A' X Y : Ab'} {b c c' : Code} {i k m n p p' r s s' w w' z : ℕ} {f f' q q' h h' e e' : ℕ → ℕ}
  {d : Need} {T : Val} {low : Bool}

def lev : Need → ℕ → ℕ | .none, _ => 0 | .all, w => w + 1 | .part n .., w => max 1 (min n (w + 1))
def skip (m : ℕ) : ℕ := if m ≤ 1 then 0 else m
theorem cut_lev (d : Need) (w : ℕ) : d.cut (w + 1) ≤ lev d w := by cases d <;> simp only [lev, Need.cut] <;> omega
theorem lev_mono (d : Need) (e : w ≤ w') : lev d w ≤ lev d w' := by cases d <;> simp only [lev] <;> omega
theorem lev_up (d : Need) (w : ℕ) : lev (up' d) w ≤ lev d w := by cases d <;> simp only [lev, up'] <;> omega
theorem lev_le {D : Need} (e : d.Le' D) (w : ℕ) : lev d w ≤ lev D w := by
  cases d <;> cases D <;> simp only [lev, Need.Le'] at e ⊢ <;> omega
theorem lev_low (m w : ℕ) : lev (.low m) w ≤ skip m := by unfold Need.low skip; split_ifs <;> simp only [lev] <;> omega
theorem lev_lowIf (c m w : ℕ) : lev (lowIf' c m) w ≤ if c ≤ 1 then 0 else skip m := by
  unfold lowIf'; split_ifs; exacts [le_rfl, lev_low ..]
theorem gate_lev (e : lev d w ≤ n) (x : ℕ) : d.gate' x ≤ if n = 0 then 0 else x := by
  cases d <;> simp only [lev, Need.gate'] at * <;> split_ifs <;> omega
abbrev want (m : ℕ) : Need := .part 1 .all (.low m)
theorem want_le (e : m ≤ n) : (want m).Le' (want n) := ⟨le_rfl, trivial, low_le' e⟩
variable (L a g) in
def Nz (c : Code) (A : Ab') (w s : ℕ) (f q h : ℕ → ℕ) : Prop := ∃ F N, Lz' L a g c A (Ab'.nat w s) F N ∧
  ∀ d n, lev d w ≤ n → F d ≤ f n + g * q n ∧ (N d).Le' (want (h n))
theorem Nz.le (H : Nz L a g c A w s f q h) (e : w ≤ w') (e' : s ≤ s') (u : ∀ n, f n ≤ f' n ∧ q n ≤ q' n ∧ h n ≤ h' n) :
    Nz L a g c A w' s' f' q' h' :=
  let ⟨F, N, h1, h2⟩ := H
  ⟨F, N, h1.into (nat_le e e'), fun d n l => have v := h2 d n ((lev_mono d e).trans l)
    ⟨v.1.trans (add_le_add (u n).1 (Nat.mul_le_mul_left g (u n).2.1)), Lazy.le_trans' v.2 (want_le (u n).2.2)⟩⟩
theorem nz_side (H : Gt' L a g c X (Ab'.nat w s) m) : Nz L a g (.comp c .fst) (node X Y) w s (fun _ => m + 2) (fun _ => 0) fun _ => 0 :=
  ⟨_, _, lz_comp (h' := lz_fst) (h := .of H), fun d n l => ⟨by beta_reduce; omega, ask_under ⟨le_rfl, Need.le_all' _, trivial⟩⟩⟩
theorem nz_low (H : Nz L a g c A w s f q h) (hw : w < 2 ^ 39) (hk : k < 2 ^ 20) :
    Nz L a g (ap .low c (.num k)) A (min w k) (min s k) (fun n => f (skip n) + s + 25) (fun n => q (skip n)) fun n => h (skip n) := by
  obtain ⟨F, N, h1, h2⟩ := H
  have sz : k.size ≤ 20 := Nat.size_le.2 hk
  refine ⟨_, _, inferInstance, fun d n l => ?_⟩
  beta_reduce
  simp only [two_fst', union_none']
  simp (disch := omega) only [no_slack]
  have := cut_lev d (min w k)
  have u := h2 _ (skip n) ((lev_lowIf (d.cut (min w k + 1)) (d.cut (min w k + 1)) w).trans (by unfold skip; split_ifs <;> omega))
  exact ⟨by have := u.1; omega, u.2⟩
theorem nz_flag (hw : w < 2 ^ 39) : Nz L a g (ap .low .snd (.num 1)) (node X (Ab'.nat w s)) 1 1 (fun _ => s + 10) (fun _ => 0) fun n => n := by
  refine ⟨_, _, Lz'.into inferInstance (nat_le (min_le_right ..) (min_le_right ..)), fun d n l => ?_⟩
  beta_reduce
  simp only [two_fst', union_none']
  rw [no_slack (by simp +ground only []; omega)]
  have := cut_lev d (min w 1); have := lev_mono d (min_le_right w 1)
  exact ⟨by simp +ground only []; omega, ask_under ⟨le_rfl, none_le' _, lowIf_le fun _ => by omega⟩⟩
theorem nz_rest (hw : w < 2 ^ 38) (hk : k < 2 ^ 20) : Nz L a g (ap .shr .snd (.num k)) (node X (Ab'.nat w s)) (w - k) (s - k)
    (fun _ => s + 26) (fun _ => 0) fun n => if n ≤ 1 then 0 else n + k := by
  have sz : k.size ≤ 20 := Nat.size_le.2 hk
  refine ⟨_, _, inferInstance, fun d n l => ?_⟩
  beta_reduce
  simp only [two_fst', union_none']
  simp (disch := omega) only [no_slack]
  have := cut_lev d (w - k)
  exact ⟨by omega, ask_under ⟨le_rfl, none_le' _, lowIf_le fun _ => by split_ifs <;> omega⟩⟩
theorem nz_add (H : Nz L a g c A w 0 f q h) (H' : Nz L a g c' A w' 0 f' q' h') (hw : w < 2 ^ 38) (hw' : w' < 2 ^ 38) :
    Nz L a g (ap .add c c') A (max w w' + 1) 0 (fun n => f n + f' n + min n w + min n w' + 4) (fun n => q n + q' n) fun n => max (h n) (h' n) := by
  obtain ⟨F, N, h1, h2⟩ := H; obtain ⟨F', N', k1, k2⟩ := H'
  refine ⟨_, _, Lz'.into inferInstance (nat_le le_rfl (by simp [sumS'])), fun d n l => ?_⟩
  beta_reduce
  simp only [addF', addN', two_fst', two_snd']
  simp (disch := omega) only [no_slack]
  have := cut_lev d (max w w' + 1)
  generalize d.cut (max w w' + 1 + 1) = x at *
  have u := h2 _ n ((lev_lowIf x x w).trans (by unfold skip; split_ifs <;> omega))
  have v := k2 _ n ((lev_lowIf x x w').trans (by unfold skip; split_ifs <;> omega))
  exact ⟨by have := u.1; have := v.1; rw [Nat.mul_add]; omega,
    union_le' (Lazy.le_trans' u.2 (want_le (le_max_left ..))) (Lazy.le_trans' v.2 (want_le (le_max_right ..)))⟩
theorem nz_top (H : Nz L a g c A w s f q h) (hi : i.size = k) (hw : w < 2 ^ 38) (hk : k < 2 ^ 38) :
    Nz L a g (ap .add c (.num i)) A (max w k + 1) (max s k + 1) (fun n => f n + min n w + min n k + s + k + 5) q h := by
  obtain ⟨F, N, h1, h2⟩ := H
  subst hi
  refine ⟨_, _, Lz'.into inferInstance (nat_le le_rfl (by unfold sumS'; split_ifs <;> omega)), fun d n l => ?_⟩
  beta_reduce
  simp only [addF', addN', two_fst', union_none']
  simp (disch := omega) only [no_slack]
  have := cut_lev d (max w i.size + 1)
  generalize d.cut (max w i.size + 1 + 1) = x at *
  have u := h2 _ n ((lev_lowIf x x w).trans (by unfold skip; split_ifs <;> omega))
  exact ⟨by have := u.1; omega, u.2⟩
theorem nz_ite (B : Nz L a g b A 1 1 e (fun _ => 0) e') (H : Nz L a g c A w s f q h) (H' : Nz L a g c' A w s f' q' h') (hw : w < 2 ^ 40) :
    Nz L a g (.ite b c c') A w s (fun n => e 2 + f n + f' n + min n (w + 1) + 2 * s + 10) (fun n => q n + q' n)
      fun n => max (e' 2) (max (h n) (h' n)) := by
  obtain ⟨G, M, b1, b2⟩ := B; obtain ⟨F, N, h1, h2⟩ := H; obtain ⟨F', N', k1, k2⟩ := H'
  refine ⟨_, _, lz_ite (h := b1) (h' := br_either h1 k1 inferInstance (w := 1) le_rfl (k := s + 3) ?_), fun d n l => ?_⟩
  · have := no_slack hw; simp only [txt, Val.size, Nat.size_zero]; omega
  beta_reduce
  have u := h2 _ n ((lev_up d w).trans l); have v := k2 _ n ((lev_up d w).trans l)
  have t := b2 (ask' d (.part (1 + 1) .none .none)) 2 (by cases d <;> simp [ask', lev])
  have := d.gate_le (1 + 1); have := rd_nat' (w := w) (s := s) d; have := cut_lev d w; have := cut_most' d (w + 1)
  exact ⟨by have := u.1; have := v.1; have := t.1; beta_reduce at *; rw [Nat.mul_add g (q n)]; omega, union_le' (Lazy.le_trans' t.2 (want_le (by omega)))
    (union_le' (Lazy.le_trans' u.2 (want_le (by omega))) (Lazy.le_trans' v.2 (want_le (by omega))))⟩
theorem nz_no (B : Gt' L a g b A zero m) (H' : Nz L a g c' A w s f q h) : Nz L a g (.ite b c c') A w s (fun n => m + f n + 1) q h :=
  let ⟨F', N', k1, k2⟩ := H'
  ⟨_, _, lz_ite (h := .of B) (h' := br_no (h := k1)), fun d n l => ⟨by have := (k2 d n l).1; beta_reduce; omega, (k2 d n l).2⟩⟩
theorem nz_zero : Nz L a g (.num 0) A w s (fun _ => 1) (fun _ => 0) fun _ => 0 :=
  ⟨_, _, lz_num.into zero_in, fun d n l => ⟨by beta_reduce; omega, none_le' _⟩⟩

def sponge (z w n : ℕ) : ℕ := if n = 0 then 0 else (z - 1) / 1088 + max 1 ((min n (w + 1) + 1086) / 1088)
theorem nz_called {j : Option ℕ} {K : Ab'} (e : ∀ t, lay L a g c t = called L g j t) (H : Gt' L a g c' X K m) [Wire' K r] [Txt' K k] [hz : Siz K z]
    (o : ∀ t, K.Has t → L.out j t = some (Shape.bits w) ∧ ∀ d, L.fee j t (.bits w) d = (Shape.bits w).reads d ∧
      L.squeeze j t (.bits w) d = squeezed 0 (.bits w) d) :
    Nz L a g (.comp c (.comp c' .fst)) (node X Y) w 0 (fun n => m + r + k + min n (w + 1) + 5) (sponge z w) fun _ => 0 := by
  have call : Lz' L a g c K (Ab'.nat w 0) (fun D => D.gate' (r + k + (D.cut (w + 1) + 1) + g * ((z - 1) / 1088 + max 1 ((D.cut (w + 1) + 1086) / 1088))) + 1)
      (ask' · .all) := ⟨fun t p => by
    rw [e, called, (o t p).1]
    refine good_laid' (has_bits' le_rfl) (fun _ => by omega) fun d D le nz _ => ⟨?_, ask_le' le nz trivial⟩
    have a1 := has_whole p; have a2 := (has_reads' (has_bits' (s := 0) (le_refl w)) le).trans (rd_nat' D); have a3 := (has_text p).2.trans hz.out
    have a4 := cut_le' le (show (Shape.bits w).width + 1 ≤ w + 1 from Nat.succ_le_succ (has_width' (has_bits' (s := 0) le_rfl)).1)
    have := gate_le' le nz (show t.whole + (Shape.bits w).reads d + g * ((t.size - 1) / 1088 + max 1 (squeezed 0 (.bits w) d)) ≤
      r + k + (D.cut (w + 1) + 1) + g * ((z - 1) / 1088 + max 1 ((D.cut (w + 1) + 1086) / 1088)) from
        add_le_add (add_le_add a1 a2) (Nat.mul_le_mul_left g (by simp only [squeezed]; omega)))
    dsimp only; rw [((o t p).2 d).1, ((o t p).2 d).2]; omega⟩
  refine ⟨_, _, lz_comp (h' := lz_comp (h' := lz_fst) (h := .of H)) (h := call), fun d n l => ⟨?_, ask_under ⟨le_rfl, Need.le_all' _, trivial⟩⟩⟩
  beta_reduce
  have := gate_lev l (r + k + (d.cut (w + 1) + 1) + g * ((z - 1) / 1088 + max 1 ((d.cut (w + 1) + 1086) / 1088)))
  have := cut_lev d w; have := cut_most' d (w + 1)
  have := Nat.mul_le_mul_left g (show (z - 1) / 1088 + max 1 ((d.cut (w + 1) + 1086) / 1088) ≤
    (z - 1) / 1088 + max 1 ((min n (w + 1) + 1086) / 1088) by omega)
  unfold sponge; split_ifs at * <;> omega
theorem lends_out {j : Option ℕ} {t : Shape} (h : j = some 1 ∨ j = some 2 ∨ j = none ∧ low) :
    (lends low).out j t = (Circuit.lent (2 ^ 14) 0).out j t := if_pos h
theorem nz_keep {K : Ab'} (H : Gt' (lends low) a g c X (node K (kn (num w))) m) [Wire' (node K (kn (num w))) r] [Txt' (node K (kn (num w))) k]
    [Siz (node K (kn (num w))) z] (hw : w < 2 ^ 32) : Nz (lends low) a g (.comp (.keep 1) (.comp c .fst)) (node X Y) w 0
      (fun n => m + r + k + min n (w + 1) + 5) (sponge z w) fun _ => 0 :=
  nz_called (j := some 1) (fun _ => rfl) H fun t p => by
    have e : t.right = .known (num w) := p.2.2
    refine ⟨(lends_out (.inl rfl)).trans ?_, fun _ => ⟨rfl, rfl⟩⟩
    rw [out_one (by rw [e]; exact Nat.size_le.2 hw), e]; rfl
theorem nz_ask (H : Gt' (lends true) a g c X (Ab'.nat w s) m) : Nz (lends true) a g (.comp .ask (.comp c .fst)) (node X Y) 2049 0
    (fun n => m + (w + 2) + (s + 3 + w / 2 ^ 64) + min n (2049 + 1) + 5) (sponge (max (w + 1) 3) 2049) fun _ => 0 :=
  nz_called (j := none) (hz := ⟨le_rfl⟩) (fun _ => rfl) H fun t p => by
    have c : tagged t = some 0 := CallsH.out t p
    refine ⟨(lends_out (.inr (.inr ⟨rfl, rfl⟩))).trans (by show (tagged t).map _ = _; rw [c]; rfl), fun d => ⟨rfl, ?_⟩⟩
    show squeezed ((tagged t).getD 0) _ d = _; rw [c]; rfl

variable (L a g) in
def Tot (c : Code) (A : Ab') (w s : ℕ) (f q e : ℕ → ℕ) : Prop := ∃ F N, Lz' L a g c A (Ab'.nat w s) F N ∧
  ∀ d n, lev d w ≤ n → F d ≤ f n + g * q n + e n * a
theorem tot_get (H : Gt' L a g c A (node (tb T (reg w)) Y) m) [Live' Y] [Wire' Y r] [Txt' Y k] (hz : Y.siz ≤ 32768) :
    Tot L a g (.comp (.op .get) c) A w 0 (fun _ => m + k + 2) (fun _ => 0) fun n => r + k + min n (w + 1) + 1 + 2 * a := by
  refine ⟨_, _, (lz_comp (h' := .of H) (h := lz_get hz)).into (reg_in le_rfl), fun d n l => ?_⟩
  beta_reduce
  have := rd_reg (w := w) d; have := cut_lev d w; have := cut_most' d (w + 1)
  have := (d.gate_le _).trans (Nat.mul_le_mul_right a (show r + k + (reg w).rd d + 2 * a ≤ r + k + min n (w + 1) + 1 + 2 * a by omega))
  omega
theorem tot_gate (B : Gt' L a g b A (Ab'.nat 1 1) m) (H : Tot L a g c A w s f q e) (hw : w < 2 ^ 40) :
    Tot L a g (.ite b c (.num 0)) A w s (fun n => m + f n + min n (w + 1) + 2 * s + 11) q e := by
  obtain ⟨F, N, h1, h2⟩ := H
  refine ⟨_, _, lz_ite (h := .of B) (h' := br_either h1 (lz_num.into (B' := Ab'.nat w s) zero_in) inferInstance (w := 1) le_rfl (k := s + 3) ?_), fun d n l => ?_⟩
  · have := no_slack hw; simp only [txt, Val.size, Nat.size_zero]; omega
  beta_reduce
  have := h2 _ n ((lev_up d w).trans l)
  have := d.gate_le (1 + 1); have := rd_nat' (w := w) (s := s) d; have := cut_lev d w; have := cut_most' d (w + 1)
  omega
theorem tot_with (H : Nz L a g c (node X (Ab'.nat w' s')) w s f q h) (B : Gt' L a g b A X m) (H' : Tot L a g c' A w' s' f' q' e) :
    Tot L a g (.comp c (.pair b c')) A w s (fun n => f n + m + f' (h n) + 2) (fun n => q n + q' (h n)) fun n => e (h n) := by
  obtain ⟨F, N, h1, h2⟩ := H; obtain ⟨F', N', k1, k2⟩ := H'
  refine ⟨_, _, lz_comp (h' := lz_pair (h := .of B) (h' := k1)) (h := h1), fun d n l => ?_⟩
  have u := h2 d n l
  have v := k2 (N d).snd (h n) ((lev_le (snd_le' u.2) w').trans ((lev_low ..).trans (by unfold skip; split_ifs <;> omega)))
  have := u.1
  beta_reduce; rw [Nat.mul_add]; omega
theorem tot_after (B : Gt' L a g b A X m) (H : Tot L a g c X w s f q e) : Tot L a g (.comp c b) A w s (fun n => f n + m + 1) q e :=
  let ⟨F, N, h1, h2⟩ := H
  ⟨_, _, lz_comp (h' := .of B) (h := h1), fun d n l => by have := h2 d n l; dsimp only; omega⟩
theorem Nz.tot (H : Nz L a g c A w s f q h) : Tot L a g c A w s f q fun _ => 0 :=
  let ⟨F, N, h1, h2⟩ := H; ⟨F, N, h1, fun d n l => by have := (h2 d n l).1; beta_reduce; omega⟩
end MoulinMajority.Counted.Forgery.Ans
