import Common.Hops.Proof.Eval
import Rime.Counted.Proof.Library.IntPad
import Rime.Counted.Proof.Library.ShapeRecMore
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option maxRecDepth 8000
namespace Rime.Counted.Steering.In
open Classical Finset Cost.Val
open Cost.Data (code)
variable {α β : Type} {E : Library} {v w : Val} {c c' : Code} {a b k m m' n N : ℕ}

abbrev rep (n : ℕ) (c' c : Code) : Code := .comp (.loop (.pair (.num 1) c)) (.pair (.num n) c')
theorem again_rep (I : ℕ → Val → Prop) (step : ∀ i < n, ∀ s, I i s → Ev E s () (fun _ => I (i + 1)) c m) : ∀ k i s, i + k = n → I i s →
    ∃ s' j, again (run E (.pair (.num 1) c)) k s = pure (s', j) ∧ I n s' ∧ j ≤ k * (m + n.size + 3) + 1
  | 0, i, s, e, h => ⟨s, 1, rfl, by subst e; exact h, by omega⟩
  | k + 1, i, s, e, h => by
    obtain ⟨s₁, j₁, h1, h2, h3⟩ := (step i (by omega) s h).out
    obtain ⟨s', j, h4, h5, h6⟩ := again_rep I step k (i + 1) s₁ (by omega) h2
    have e1 : run E (.pair (.num 1) c) s = pure (pair (num 1) s₁, 2 + j₁ + 1) := by simp only [run, h1]; rfl
    refine ⟨s', 2 + j₁ + 1 + j + (k + 1).size, ?_, h5, ?_⟩
    · rw [again, e1]; show (if num 1 = num 0 then _ else again _ k s₁).bind _ = _
      rw [if_neg (by simp), h4]; rfl
    · have := Nat.size_le_size (show k + 1 ≤ n by omega)
      rw [Nat.add_mul]; omega
theorem Ev.rep {x : α} {e : β} {r : _root_.Cost.Rep α} {r' : _root_.Cost.Rep β} (I : ℕ → Val → Prop) (h : Ev E v x r c' m') (start : ∀ s, r x s → I 0 s)
    (step : ∀ i < n, ∀ s, I i s → Ev E s () (fun _ => I (i + 1)) c m) (stop : ∀ s, I n s → r' e s) :
    Ev E v e r' (In.rep n c' c) (n * (m + n.size + 3) + m' + n.size + 4) := by
  obtain ⟨s, j, h1, h2, h3⟩ := h.out
  obtain ⟨s', j', h4, h5, h6⟩ := again_rep I step n 0 s (by omega) (start s h2)
  refine ⟨s', n.size + 1 + j + 1 + j' + 1, ?_, stop s' h5, by omega⟩
  simp only [run, h1]
  show (again (run E (.pair (.num 1) c)) n s).bind _ = _
  rw [h4]; rfl

def itself : _root_.Cost.Rep Val := fun a w => w = a
theorem evVal {x : Val} (h : run E c v = pure (x, m)) (l : m ≤ n := by decide) : Ev E v x itself c n := ⟨_, _, h, rfl, l⟩

def seq (r : _root_.Cost.Rep α) (n : ℕ) : _root_.Cost.Rep (ℕ → α) := fun f w => ∀ i < n, r (f i) (Val.snd^[i] w).fst
theorem seq.drop {r : _root_.Cost.Rep α} {f : ℕ → α} (h : seq r n f w) (e : k + m ≤ n) : seq r m (fun i => f (k + i)) (Val.snd^[k] w) :=
  fun i hi => by rw [← Function.iterate_add_apply, Nat.add_comm i]; exact h _ (by omega)
theorem snd_spine : ∀ (i : ℕ) (l : List Val), Val.snd^[i] (spine l) = spine (l.drop i)
  | 0, _ => rfl
  | i + 1, [] => by rw [Function.iterate_succ_apply]; exact (snd_spine i []).trans (by simp)
  | i + 1, _ :: l => snd_spine i l
theorem seq_of_listed {r : _root_.Cost.Rep α} {f : ℕ → α} (h : listed r (fun i : Fin n => f i) w) : seq r n f w := fun i hi => by
  obtain ⟨g, rfl, h⟩ := h
  rw [snd_spine, spine_drop g hi]; exact h ⟨i, hi⟩
theorem Ev.toSeq {r : _root_.Cost.Rep α} {f : ℕ → α} [Fixed n] (h : Ev E v (fun i : Fin n => f i) (table r) c m) :
    Ev E v f (seq r n) (.comp (upToBy .snd (.num 0) storeRound) (.pair c (.num n)))
      (m + wd n + 1 + (n * (5 * n.size + 30 + 2 * n.size + 17) + 1 + 1 + 9) + 1) :=
  (h.unload (hn := ⟨evFixedUpto⟩)).as fun _ => seq_of_listed
abbrev tailRound : Code := .pair (.comp .snd (.comp .fst .snd)) (ap .put (.comp .snd .snd) (.pair (.comp .snd .fst) (.comp .fst .snd)))
theorem Ev.tails {r : _root_.Cost.Rep α} {f : ℕ → α} (h : Ev E v f (seq r (N + n)) c m) :
    Ev E v (fun (j : Fin N) k => f (j + k)) (table (seq r n)) (.comp (.comp .snd (upTo N (.pair .id (.num 0)) tailRound)) c)
      (m + (N * (2 * N.size + 22 + 2 * N.size + 17) + 3 + N.size + 10 + 1 + 1) + 1) := h.comp fun w p => by
  have loop := Ev.upTo (E := E) (v := w) (n := N) (x := ()) (e := ()) (r := fun _ s => s = pair w (num 0))
    (r' := fun _ s => ∀ j < N, s.snd.get (num j).path = Val.snd^[j] w) (c := tailRound) (c' := .pair .id (.num 0))
    (m := 2 * N.size + 22) (m' := 3)
    (fun i s => s.fst = Val.snd^[i] w ∧ ∀ j < i, s.snd.get (num j).path = Val.snd^[j] w) ⟨_, _, rfl, rfl, le_rfl⟩
    (fun _ e => ⟨by rw [e]; rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩) (fun i hi s ⟨g, g'⟩ => by
      have := Nat.size_le_size hi.le
      refine ⟨pair s.fst.snd (s.snd.put (num i).path s.fst), 5 + (3 + 7 + 1 + 2 * (i.size + 1) + 1) + 1, rfl, ⟨?_, fun j hj => ?_⟩,
        by omega⟩
      · rw [Function.iterate_succ_apply', ← g]; rfl
      · change (s.snd.put _ _).get _ = _
        rw [get_put]; split_ifs with e
        · rw [g, Val.num.inj e]
        · exact g' j (lt_of_le_of_ne (by omega) fun e' => e (congrArg num e')))
    fun s g => g.2
  exact loop.comp fun t g => ⟨_, 1, rfl, fun j => by
    change seq r n _ (t.snd.get (num j).path); rw [g j j.isLt]; exact p.drop (by omega), le_rfl⟩

namespace Quick
scoped instance (priority := 1100) {i : Fin (k * 256)} [h : Ev E v (i.val / 2 ^ 8) (sized b) c m] : Ev E v i.divNat (sized b) c m := h.fin rfl
scoped instance (priority := 1100) {i : Fin (k * 256)} [h : Ev E v (i.val % 2 ^ 8) (sized b) c m] : Ev E v i.modNat (sized b) c m := h.fin rfl
scoped instance (priority := 1100) {x : ℕ} [Fixed k] [h : Ev E v x (sized a) c m] :
    Ev E v (x * 2 ^ k) (sized (a + k)) (ap .shl c (.num k)) (m + wd k + 1 + (a + wd k + k) + 1) := h.shl evFixed le_rfl
scoped instance (priority := 1100) {i : Fin k} {j : Fin 256} [h : Ev E v (j.val + i.val * 2 ^ 8) (sized b) c m] :
    Ev E v (finProdFinEquiv (i, j)) (sized b) c m := h.fin (by rw [finProdFinEquiv_apply_val, mul_comm]; rfl)
end Quick
abbrev consRound (n : ℕ) (c : Code) : Code := .pair (.comp c (.pair (.comp .fst .fst) (ap .sub (.num (n - 1)) (.comp .snd .fst)))) .snd
theorem Ev.listBy {f : Fin n → β} {r : _root_.Cost.Rep β} (h : ∀ i : Held (sized (wd n) : _root_.Cost.Rep (Fin n)), Ev E (pair v i.w) (f i.a) r c m) :
    Ev E v f (listed r) (upTo n (.num 0) (consRound n c)) (n * (m + 3 * n.size + 14 + 2 * n.size + 17) + 1 + n.size + 10) := by
  choose g j h1 h2 h3 using fun i : Fin n => (h (index i le_rfl)).out
  refine Ev.upTo (x := ()) (r := fun _ s => s = num 0) (fun i s => s = spine ((List.ofFn g).drop (n - i))) ⟨_, _, rfl, rfl, le_rfl⟩
    (fun _ u => by rw [u, List.drop_eq_nil_of_le (by simp)]; rfl) (fun i e s u => ?_)
    fun _ u => ⟨g, by rw [u, Nat.sub_self, List.drop_zero], h2⟩
  have e' : n - (i + 1) < n := by omega
  have := Nat.size_le_size e.le; have := Nat.size_le_size (Nat.sub_le n 1)
  have a1 : Ev E (pair (pair v (num i)) s) _ itself (.pair (.comp .fst .fst) (ap .sub (.num (n - 1)) (.comp .snd .fst))) (3 * n.size + 11) :=
    evVal (x := pair v (num (n - 1 - i))) (m := 3 + ((n - 1).size + 1 + 3 + 1 + ((n - 1).size + i.size + 1) + 1) + 1) rfl (by omega)
  have a2 := a1.comp (e' := g ⟨_, e'⟩) (r' := itself) fun _ t => by
    rw [show _ = _ from t, show n - 1 - i = n - (i + 1) by omega]; exact ⟨_, _, h1 ⟨_, e'⟩, rfl, h3 _⟩
  refine ((a2.two (evVal (c := .snd) (n := 1) rfl)).le (by omega)).as fun _ ⟨_, _, t, t', t''⟩ => ?_
  rw [t, t', t'', spine_drop _ e', show n - (i + 1) + 1 = n - i by omega, ← u]; rfl

abbrev Six (α : Type) := (α × α × α) × α × α × α
def six (f : Fin 6 → α) : Six α := ((f 0, f 1, f 2), f 3, f 4, f 5)
abbrev sixes (r : _root_.Cost.Rep α) : _root_.Cost.Rep (Six α) := both (both r (both r r)) (both r (both r r))
abbrev cellAt (i : ℕ) : Code := ap .get .id (.num i)
instance {f : Fin 6 → α} {r} [h : Ev E v f (table r) c m] : Ev E v (six f) (sixes r)
    (.comp (.pair (.pair (cellAt 0) (.pair (cellAt 1) (cellAt 2))) (.pair (cellAt 3) (.pair (cellAt 4) (cellAt 5)))) c) (m + 77 + 1) :=
  h.comp fun _ p => ⟨_, _, rfl, ⟨⟨p 0, p 1, p 2⟩, p 3, p 4, p 5⟩, by simp only [Op.run, Val.fst, Val.snd, Val.size]; decide +kernel⟩
abbrev row : _root_.Cost.Rep (Fin 256 → ℕ) := table (upto 1849)
def hit (x : Six (Fin 256 → ℕ)) (y : Six (Fin 256)) : ℕ :=
  x.1.1 y.1.1 + x.1.2.1 y.1.2.1 + x.1.2.2 y.1.2.2 + (x.2.1 y.2.1 + x.2.2.1 y.2.2.1 + x.2.2.2 y.2.2.2)
theorem hit_six (f : Fin 6 → Fin 256 → ℕ) (g : Fin 6 → Fin 256) : hit (six f) (six g) = ∑ i, f i (g i) := by
  simp only [hit, six, Fin.sum_univ_six]; omega
theorem hit_made : Made 140 fun c => ∀ E x y u w, sixes row x u → sixes (sized 9) y w → Ev E (pair u w) (hit x y) (upto 11094) c 332 :=
  ⟨_, fun E x y u w p p' => have : Var (pair u w) x _ .fst 1 := ⟨fun _ => ⟨_, _, rfl, p, le_rfl⟩⟩; have : Has _ y w := ⟨p'⟩
    Ev.le (Ev.want (r := upto (1849 + 1849 + 1849 + (1849 + 1849 + 1849))) (h := by unfold hit; infer_instance)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
abbrev scoreRound : Code := .pair (.comp .snd .fst) (.pair (.comp .snd (.comp .fst .snd))
  (ap .add (.comp .snd .snd) (.comp hit_made.code (.pair (.comp .fst .fst) (.comp .fst (.comp .fst .snd))))))
theorem score_made : Made 200 fun c => ∀ E X Y u w, seq (sixes row) 256 X u → seq (sixes (sized 9)) 256 Y w →
    Ev E (pair u w) (∑ k ∈ range 256, hit (X k) (Y k)) (upto 2840064) c 104230 :=
  ⟨.comp (.comp .snd .snd) (rep 256 (.pair .fst (.pair .snd (.num 0))) scoreRound), fun E X Y u w p p' => by
    refine ((Ev.rep (x := ()) (e := ()) (r := fun _ s => s = pair u (pair w (num 0))) (m := 395) (m' := 5)
      (r' := fun _ s => upto 2840064 (∑ k ∈ range 256, hit (X k) (Y k)) s.snd.snd)
      (fun i s => s = pair (Val.snd^[i] u) (pair (Val.snd^[i] w) (num (∑ k ∈ range i, hit (X k) (Y k)))) ∧
        ∑ k ∈ range i, hit (X k) (Y k) ≤ 11094 * i) ⟨_, _, rfl, rfl, le_rfl⟩ (fun _ e => ⟨e, le_rfl⟩) (fun i hi s ⟨e, l⟩ => ?_)
      fun s ⟨e, l⟩ => ⟨by rw [e]; rfl, l⟩).comp fun _ g => ⟨_, _, rfl, g, le_rfl⟩).le (by decide +kernel)
    have h1 : Ev E s _ itself (.pair (.comp .fst .fst) (.comp .fst (.comp .fst .snd))) 9 := evVal rfl
    have h2 := h1.comp fun _ g => (show _ = _ from g) ▸ hit_made.spec E (X i) (Y i) s.fst.fst s.snd.fst.fst (e ▸ p i hi) (e ▸ p' i hi)
    have h3 : Ev E s (∑ k ∈ range i, hit (X k) (Y k)) (upto 2828970) (.comp .snd .snd) 3 :=
      ⟨_, _, rfl, ⟨by rw [e]; rfl, by omega⟩, le_rfl⟩
    have h4 := (inferInstance : Want E s (∑ k ∈ range i, hit (X k) (Y k) + hit (X i) (Y i)) (upto (2828970 + 11094)) _ _).out
    have h5 : Ev E s _ itself (.comp .snd .fst) 3 := evVal rfl
    have h6 : Ev E s _ itself (.comp .snd (.comp .fst .snd)) 5 := evVal rfl
    refine ((h5.two (h6.two h4)).le (by decide +kernel)).as fun _ ⟨_, _, e₁, g₁, _, _, e₂, g₂, g₃, _⟩ => ⟨?_, ?_⟩
    · rw [e₁, e₂, g₁, g₂, g₃, e, Function.iterate_succ_apply', Function.iterate_succ_apply', sum_range_succ]; rfl
    · have := h2.most; rw [sum_range_succ]; omega, Sized.out.trans (by decide +kernel)⟩
end Rime.Counted.Steering.In
