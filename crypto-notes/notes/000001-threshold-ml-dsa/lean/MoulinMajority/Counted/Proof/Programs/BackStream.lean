import MoulinMajority.Counted.Proof.Programs.BackCode
import MoulinMajority.Counted.Proof.Programs.Base
import MoulinMajority.Proof.ByteEncode
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Programs.Back
open Classical Finset Shared.Games Shared.GamesMoulin Common Cost.Val MoulinMajority
open Cost.Data (code)
open Moulin.Engine (nth)
open scoped ENNReal
variable {Q α β : Type} {R : Q → Type} {δ : ℝ≥0∞} {J : Port Q R} {E : Library} {v : Val} {r : Cost.Rep β} {c c' c'' cw : Code}
  {b m m' m'' mw w W B N : ℕ} {T : α → Prop} {p : PMF α} {k : ℝ≥0∞}

def word (w : ℕ) (s : Stream) (n : ℕ) : ℕ := integer (s.read (w * n) w)
def lay (w W : ℕ) (a : ℕ → ℕ) (s : Stream) : Stream :=
  fun j => if j.val < w * W then .ofNat 256 (a (j / w) / 256 ^ (j.val % w)) else s j
theorem place {n i : ℕ} (hn : n < W) (hi : i < w) : w * n + i < w * W := by
  have := Nat.mul_le_mul_left w (show n + 1 ≤ W from hn); rw [Nat.mul_succ] at this; omega
theorem word_lay (hw : w * W ≤ 2 ^ 25) (a : ℕ → ℕ) (s : Stream) {n : ℕ} (hn : n < W) : word w (lay w W a s) n = a n % 256 ^ w := by
  rw [← Byte.integer_le, word, Stream.read, le]
  refine congrArg integer (List.map_congr_left fun i hi => ?_)
  have hi := List.mem_range.1 hi; have e := place hn hi
  rw [nth, dif_pos (e.trans_le hw), lay]
  simp only [if_pos e, Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mul_add_div (show w > 0 by omega), Nat.div_eq_of_lt hi, add_zero]
theorem integer_body : ∀ d : Bytes, integer d = Cost.body d
  | [] => rfl
  | z :: d => by rw [body_cons, ← integer_body d]; rfl
theorem word_lt (s : Stream) (n : ℕ) : word w s n < 256 ^ w := by
  have := body_lt (s.read (w * n) w); rwa [← integer_body, ← pow8, Stream.read, List.length_map, List.length_range] at this
theorem div_lt {j : ℕ} (h : j < w * W) : j / w < W := Nat.div_lt_of_lt_mul h
theorem lay_congr {a a' : ℕ → ℕ} (h : ∀ n < W, a n = a' n) : lay w W a = lay w W a' := by
  funext s j; unfold lay; split_ifs with e; exacts [by rw [h _ (div_lt e)], rfl]
theorem lay_word (s : Stream) : lay w W (word w s) s = s := by
  funext j; unfold lay; split_ifs with e; swap; rfl
  have p : 0 < w := Nat.pos_of_ne_zero fun z => by simp [z] at e
  have l := Nat.mod_lt j.val p
  refine Fin.ext ?_
  rw [Fin.val_ofNat, word, integer_body, pow8]
  refine (body_getD _ _).trans ?_
  rw [Stream.read,
    List.getD_eq_getElem _ _ (by simpa using l), List.getElem_map, List.getElem_range, Nat.div_add_mod, nth, dif_pos j.isLt]
theorem flat_lay (h : Flat p T k) (hw : w * W ≤ 2 ^ 25) (rd : α → ℕ → ℕ) (mk : (ℕ → ℕ) → α)
    (h1 : ∀ f g, (∀ n < W, f n = g n) → mk f = mk g) (h2 : ∀ f, ∀ n < W, rd (mk f) n = f n) (h3 : ∀ a, mk (rd a) = a)
    (h4 : ∀ a, T a → ∀ n < W, rd a n < 256 ^ w) :
    ∃ k', Flat (p.bind fun a => (unif Stream).map (lay w W (rd a))) (fun s => T (mk (word w s))) k' :=
  h.lens (fun s => mk (word w s)) (fun a => lay w W (rd a))
    (fun a s t => (h1 _ _ fun n hn => by rw [word_lay hw _ _ hn, Nat.mod_eq_of_lt (h4 a t n hn)]).trans (h3 a))
    (fun u s => h1 _ _ fun n hn => by rw [word_lay hw _ _ hn, h2 _ n hn, Nat.mod_eq_of_lt (word_lt u n)])
    (fun s => by rw [lay_congr (h2 _), lay_word])
    fun a a' s => by funext j; unfold lay; split_ifs <;> rfl

abbrev overCode (cn c' c : Code) : Code := upToBy cn c' (ap .put .snd (.pair (.comp .snd .fst) (.comp c .fst)))
theorem Ev.over {P : ℕ → Val → Prop} {a K : ℕ} (hB : Ev E v B (upto N) c'' m'')
    (h : Ev E v () (fun _ t => t.size ≤ a ∧ ∀ j, B ≤ j → j < K → P j (t.get (num j).path)) c' m')
    (step : ∀ j < B, Ev E (pair v (num j)) () (fun _ u => P j u ∧ u.size ≤ b) c m) :
    Ev E v () (fun _ t => t.size ≤ a + N * (b + 4 * wd N) ∧ ∀ j < K, P j (t.get (num j).path)) (overCode c'' c' c)
      (N * (m + 4 * N.size + 28) + m' + m'' + 9) := by
  refine (Ev.upToBy (m := m + 2 * N.size + 11) (fun i t => t.size ≤ a + i * (b + 4 * wd N) ∧ ∀ j, j < i ∨ B ≤ j → j < K → P j (t.get (num j).path)) hB h
    (fun t u => ⟨by simpa using u.1, fun j e => u.2 j (by omega)⟩) (fun i e s u => ?_) fun t u =>
      ⟨u.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hB.most) _), fun j => u.2 j (by omega)⟩).le (by ring_nf; omega)
  obtain ⟨x, j, h1, h2, h3⟩ := (step i e).out
  have := Nat.size_le_size (e.le.trans hB.most)
  refine ⟨s.put (num i).path x, 1 + (3 + (1 + j + 1) + 1) + 1 + 2 * (i.size + 1) + 1, ?_, ⟨?_, fun z hz hK => ?_⟩, by omega⟩
  · simp only [run]; show ((((run E c (pair v (num i))).bind _).bind _).bind _).bind _ = _
    rw [h1]; rfl
  · have := size_put x (num i).path s; have := length_path (num i); have := u.1; have := h2.2
    simp only [Val.size, wd_eq, Nat.succ_mul] at *; omega
  · rw [get_put]; split_ifs with e'
    · rw [Val.num.inj e']; exact h2.1
    · exact u.2 z (by have : z ≠ i := fun e'' => e' (congrArg num e''); omega) hK

abbrev Blocks := Fin (2 ^ 19) → Fin 64 → Fin 256
def join (U : Blocks) : Stream := fun i => U ⟨i / 64, by omega⟩ (.ofNat 64 i)
theorem join_at (U : Blocks) (j : Fin (2 ^ 19)) (i : Fin 64) : join U ⟨64 * j + i, by omega⟩ = U j i :=
  congrArg₂ U (Fin.ext (show (64 * j.val + i.val) / 64 = j by omega)) (Fin.ext (show (64 * j.val + i.val) % 64 = i by omega))
theorem join_bij : Function.Bijective join := Function.bijective_iff_has_inverse.2
  ⟨fun s j i => s ⟨64 * j + i, by omega⟩, fun U => funext₂ (join_at U),
   fun s => funext fun i => congrArg s (Fin.ext (show 64 * (i.val / 64) + i.val % 64 = i by omega))⟩
theorem read_block (s : Stream) {j : ℕ} (h : j < 2 ^ 19) : s.read (64 * j) 64 = List.ofFn fun i : Fin 64 => s ⟨64 * j + i, by omega⟩ :=
  List.ext_getElem (by simp [Stream.read]) fun i h1 h2 => by
    have : i < 64 := by simpa using h2
    simp only [Stream.read, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [nth, dif_pos]
def thin : Cost.Rep Stream := fun s w => w.size ≤ 2 ^ 29 ∧ ∀ j < 2 ^ 19, w.get (num j).path = code (s.read (64 * j) 64)
theorem join_made : Made 90 fun c => ∀ (E : Library) U w, table (sized 514) U w → Ev E w (join U) thin c (2 ^ 28) := by
  apply Exists.intro; refine ⟨fun E U w h => ?_, ?_⟩
  · have : Has _ U w := ⟨h⟩
    apply Ev.le
    · apply Ev.as
      · apply Ev.over (P := fun j u => u = code ((join U).read (64 * j) 64)) (K := 2 ^ 19) (a := 1) (b := 514) (B := 2 ^ 19) evFixedUpto
          (c' := .num 0) ⟨_, 1, rfl, ⟨le_rfl, fun j e e' => by omega⟩, le_rfl⟩
        intro j e
        let i : Held (sized (wd (2 ^ 19)) : Cost.Rep (Fin (2 ^ 19))) := index ⟨j, e⟩ le_rfl
        refine (inferInstance : Ev E (pair w i.w) (U i.a) _ _ _).as fun u g => ⟨?_, g.2⟩
        rw [g.1, read_block _ e]
        exact congrArg (fun f : Fin 64 → Fin 256 => code f) (funext fun l => (join_at U ⟨j, e⟩ l).symm)
      · exact fun u g => ⟨g.1.trans (by decide +kernel), g.2⟩
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem Ex.mapLaw {l : PMF α} {f : α → β} {s : Cost.Rep α} (h : Cost.Ex E δ J v (sample l) s c m)
    (h' : ∀ a u, s a u → Ev E (pair v u) (f a) r c' m') : Cost.Ex E δ J v (sample (l.map f)) r (.comp c' (.pair .id c)) (m + m' + 3) :=
  (Ex.map (h := h) (s := fun _ => r) (h' := fun z => h' z.a z.w z.ok)).alike (alike_map l f)
theorem Ex.bindLaw {l : PMF α} {f : α → PMF β} {s : Cost.Rep α} (h : Cost.Ex E δ J v (sample l) s c m)
    (h' : ∀ a u, s a u → Cost.Ex E δ J (pair v u) (sample (f a)) r c' m') :
    Cost.Ex E δ J v (sample (l.bind f)) r (.comp c' (.pair .id c)) (m + m' + 3) :=
  (Ex.bind (h := h) (f := fun _ => r) (h' := fun z => h' z.a z.w z.ok)).alike (alike_bind l f)
theorem unif_made : Made 200 fun c => ∀ (E : Library) [Flips E] δ (Q : Type) (R : Q → Type) (J : Port Q R) v,
    Cost.Ex E δ J v (sample (unif Stream)) thin c (2 ^ 31 - 2 ^ 10) := by
  apply Exists.intro; refine ⟨fun E _ δ Q R J v => ?_, ?_⟩
  · rw [← unif_bij join_bij]
    have D : Cost.Ex E δ J v (sample (unif Blocks)) (table (sized (8 * 64 + 2))) _ _ := inferInstance
    exact (Ex.mapLaw D fun U u g => evAfter (c' := .snd) (k := 1) (join_made.spec E U u g) rfl).mono (fun _ _ => id) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem thin_stream (s : Stream) (u : Val) (h : thin s u) : stream s u := ⟨h.1.trans (by decide), h.2⟩

theorem lay_made (cw cB c : Code) : Made (2 * cw.size + cB.size + c.size + 400) fun g =>
    ∀ (E : Library) [Flips E] δ (Q : Type) (R : Q → Type) (J : Port Q R) v w W B N mw m' m (a : ℕ → ℕ), Ev E v w (upto 16) cw mw →
    Ev E v B (upto N) cB m' → w * W = 64 * B → N ≤ 2 ^ 19 → (∀ n < W, Ev E (pair v (num n)) (a n) (sized 130) c m) →
    Cost.Ex E δ J v (sample ((unif Stream).map (lay w W a))) stream g (2 ^ 31 + m' + N * (64 * (m + 2 * mw) + 160000)) := by
  apply Exists.intro; refine ⟨fun E _ δ Q R J v w W B N mw m' m a hw hB e hN h => ?_, ?_⟩
  · have sN : N.size ≤ 20 := (Nat.size_le_size hN).trans (by decide +kernel)
    have hB' := hB.most
    apply Ex.mono (hr := fun _ _ => id)
    · apply Ex.mapLaw (unif_made.spec E δ Q R J v)
      intro s u g
      apply Ev.as
      · apply Ev.over (P := fun j u => u = code ((lay w W a s).read (64 * j) 64)) (K := 2 ^ 19) (a := 2 ^ 29) (b := 514) hB.inRound
          (c' := .snd) (m := 64 * (m + 2 * mw) + 160000 - 200) ⟨_, 1, rfl, ⟨g.1, fun j e₁ e₂ => by
            rw [Val.snd, g.2 j e₂, read_block _ e₂, read_block _ e₂]
            exact congrArg (fun f : Fin 64 → Fin 256 => code f) (funext fun i => (if_neg (by simp only; omega)).symm)⟩, le_rfl⟩
        · intro j e₁
          have e₂ : j < 2 ^ 19 := by omega
          let f (i : Fin 64) : Fin 256 := .ofNat 256 (a ((64 * j + i) / w) / 2 ^ ((64 * j + i) % w * 2 ^ 3))
          have F : ∀ i : Held (sized (wd 64) : Cost.Rep (Fin 64)), Ev E (pair (pair (pair v u) (num j)) i.w) (f i.a) (sized (wd 256)) _ _ := fun i => by
            have : Has (upto (2 ^ 19)) j (num j) := ⟨rfl, e₂.le⟩
            have P : Ev E (pair (pair (pair v u) (num j)) i.w) (64 * j + i.a) (sized 28) _ _ := Ev.tight inferInstance (by
              have := i.a.isLt; exact Nat.succ_le_succ (Nat.size_le.2 (by omega)))
            have Wd := (hw.inRound (s := u)).inRound (s := num j) |>.inRound (s := i.w) |>.as (e' := w) (r' := sized 6) fun _ t =>
              ⟨t.1, (upto_sized t).2.trans (by decide +kernel)⟩
            have l : (64 * j + i.a) / w < W := div_lt (by have := i.a.isLt; omega)
            have p : 0 < w := Nat.pos_of_ne_zero fun z => by simp [z] at e; omega
            have A := Ev.call (v := v) (u := pair (pair (pair v u) (num j)) i.w) (cv := .comp .fst (.comp .fst .fst)) (k := 5) rfl (inferInstance : Ev E _ ((64 * j + i.a) / w) (sized 28) _ _) (h _ l)
            have S := ((inferInstance : Ev E (pair (pair (pair v u) (num j)) i.w) ((64 * j + i.a) % w) (sized 28) _ _).shl (ev_num 3 3) le_rfl)
            have X := A.shr S
            exact X.comp (c' := ap .low .id (.num 8)) (m' := 150) fun x t => Ev.le (Ev.as (Ev.low (a := 130) ⟨x, 1, rfl, t, le_rfl⟩ (ev_num 8 5))
              fun _ t' => ⟨t'.1, t'.1 ▸ Small.out (f i.a)⟩) (by decide)
          refine ((inferInstance : Ev E _ (fun i => asIs (f i)) (sized (8 * 64 + 2)) _ _).as fun x t => ⟨?_, t.2⟩).le (by
            simp only [show Nat.size 64 = 7 by decide +kernel, show wd 256 = 10 by decide +kernel, show wd 64 = 8 by decide +kernel,
              show wd (2 ^ 19) = 21 by decide +kernel]; omega)
          rw [t.1, read_block _ e₂]
          refine congrArg (fun f : Fin 64 → Fin 256 => code f) (funext fun i => ?_)
          have := i.isLt
          simp only [lay, asIs, f]; rw [if_pos (by omega), pow8, mul_comm 8]; rfl
      · refine fun x t => ⟨t.1.trans ?_, t.2⟩
        have := Nat.mul_le_mul hN (show 514 + 4 * wd N ≤ 598 by rw [wd_eq]; omega); omega
    · have := Nat.mul_le_mul_left N (show 64 * (m + 2 * mw) + 160000 - 200 + 4 * N.size + 28 ≤ 64 * (m + 2 * mw) + 160000 by omega)
      omega
  · have : Sized cw cw.size := ⟨le_rfl⟩; have : Sized cB cB.size := ⟨le_rfl⟩; have : Sized c c.size := ⟨le_rfl⟩
    refine Sized.out.trans ?_
    simp only [show Nat.size 64 = 7 by decide +kernel, show Nat.size (64 - 1) = 6 by decide +kernel, show Nat.size 8 = 4 by decide +kernel,
      show Nat.size 3 = 2 by decide +kernel, Nat.size_one, Nat.size_zero]; omega
def layCode (cw cB c : Code) : Code := (lay_made cw cB c).code
instance {s s' s''} [h : Sized cw s] [h' : Sized c' s'] [h'' : Sized c s''] : Sized (layCode cw c' c) (2 * s + s' + s'' + 400) :=
  ⟨(lay_made cw c' c).choose_spec.2.trans (by have := h.out; have := h'.out; have := h''.out; omega)⟩
theorem Ex.lay [Flips E] {a : ℕ → ℕ} (hw : Ev E v w (upto 16) cw mw) (hB : Ev E v B (upto N) c' m') (e : w * W = 64 * B)
    (hN : N ≤ 2 ^ 19) (h : ∀ n < W, Ev E (pair v (num n)) (a n) (sized 130) c m) :
    Cost.Ex E δ J v (sample ((unif Stream).map (Back.lay w W a))) stream (layCode cw c' c) (2 ^ 31 + m' + N * (64 * (m + 2 * mw) + 160000)) :=
  (lay_made cw c' c).spec E δ Q R J v w W B N mw m' m a hw hB e hN h
end MoulinMajority.Counted.Programs.Back
