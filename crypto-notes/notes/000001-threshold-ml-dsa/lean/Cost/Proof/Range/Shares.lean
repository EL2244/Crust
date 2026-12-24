import Cost.Proof.Range.Tools
import Cost.Proof.Nilas.Tools
/-! # The coins of a lot and the shares of its values -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Range
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
variable {F : Form} {V : View F} [Roomy F] {E : Library} {v : Val}

theorem f_size : F.G.f.size ≤ 6 := Nat.size_le.2 (by have := (small (F := F)).2.2.2.2.2; omega)
instance (priority := 1200) upF : Up E v F.G.f 42 (.num F.G.f) 7 := ⟨⟨_, _, rfl, ⟨rfl, (small (F := F)).2.2.2.2.2⟩, Nat.succ_le_succ f_size⟩⟩
instance (priority := 1200) sizedF : Sized (.num F.G.f) 7 := ⟨Nat.succ_le_succ f_size⟩
abbrev ops : Rep (Fin 17 → Fq) := table (sized (wd q))
abbrev dealt : Rep Dealt := both ops (vec 5)
/-- The short vector, the opening, the first part modulo q, and the coefficients. -/
def coin {G : Setting} : Rep (Coins G) := fun c w => pairOf 24 c.x w.fst ∧ ops c.op w.snd.fst ∧ vec 5 (modq c.x.1) w.snd.snd.fst ∧ table dealt c.coef w.snd.snd.snd
theorem lot_made : Made 60100 fun c => ∀ (Q : Type) (R : Q → Type) (J : Port Q R) {V : View F} (a : Lot V.G),
    Ex lib 0 J (code a) (sample (lotLaw a)) (pairOf 24) c (2 ^ 30 + 200) := by
  obtain ⟨-, -, -, -, -, hΛ, hk, -⟩ := Roomy.out (F := F)
  have s : F.ks.size ≤ 14 := Nat.size_le.2 (by omega)
  have : Sized (.num F.ks) 15 := ⟨Nat.succ_le_succ s⟩
  apply Exists.intro
  refine ⟨fun Q R J {V} a => ?_, ?_⟩
  · have x : Ev lib (code a) a.val (sized 15) .id 1 := ⟨_, _, rfl, ⟨rfl, Nilas.size_nat (k := 14) (by have := a.2; change a.val < F.Λ at this; omega)⟩, le_rfl⟩
    have y : Ev lib (code a) F.ks (sized 15) (.num F.ks) 15 := ev_num _ 15 (Nat.succ_le_succ s)
    rw [lotLaw, apply_ite sample]
    exact (Nilas.ex_if (inferInstance : Ev lib (code a) (a.val < F.ks) (sized _) _ _) (fun _ => (share_made (F := F)).spec _ _ J _)
      fun _ => (nonce_made (F := F)).spec _ _ J _).mono (fun _ _ => id) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem coef_made : Made 400 fun c => ∀ (Q : Type) (R : Q → Type) (J : Port Q R) v,
    Ex lib 0 J v (sample (unif (Fin F.G.f → Dealt))) (table dealt) c 9000000 :=
  ⟨_, fun Q R J v => Ex.mono inferInstance (fun _ _ => id) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem coin_made : Made 61500 fun c => ∀ (Q : Type) (R : Q → Type) (J : Port Q R) {V : View F} (e : Label V.G),
    Ex lib 0 J (code e.2.2) (sample (Point.law (.coins e))) coin c (2 ^ 30 + 12000000) := by
  apply Exists.intro
  refine ⟨fun Q R J {V} e => ?_, ?_⟩
  · refine Ex.alike ((alike_bind _ _).trans (Alike.bind_right _ fun x => (alike_bind _ _).trans (Alike.bind_right _ fun o =>
      alike_map (unif (Fin F.G.f → Dealt)) fun k => (⟨x, o, k⟩ : Coins V.G)))) (by
      exact (Nilas.ex_bind' ((lot_made (F := F)).spec Q R J (V := V) e.2.2) fun x => Nilas.ex_bind'
        (Ex.mono (inferInstance : Ex lib 0 J _ (sample (unif (Fin 17 → Fq))) (table (sized (wd q))) _ _) (fun _ _ => id) (show _ ≤ 3000 by decide +kernel)) fun o =>
        Ex.mapBy ((coef_made (F := F)).spec Q R J _) fun k =>
          (((⟨_, _, rfl, x.ok, le_rfl⟩ : Ev lib (pair (pair (pair _ x.w) o.w) k.w) x.a (pairOf 24) (.comp .snd (.comp .fst .fst)) 5).two
            ((Short.ev_sf o.ok).two (((⟨_, _, rfl, x.ok.1, le_rfl⟩ : Ev lib (pair (pair (pair _ x.w) o.w) k.w) x.a.1 (table (sized 24))
              (.comp .fst (.comp .snd (.comp .fst .fst))) 7).comp (modq5.spec 24 _ _)).two (ev_snd k.ok)))).as
            fun _ ⟨_, _, e₁, a, _, _, e₂, b, _, _, e₃, c, d⟩ => by subst e₁ e₂ e₃; exact ⟨a, b, c, d⟩)).mono (fun _ _ => id) (by decide +kernel)) (.mute _ fun _ _ _ => trivial)
  · exact Sized.out.trans (by decide +kernel)
/-- The powers of a point, from the first on. -/
theorem powers_made : Made 200 fun c => ∀ E (x : Fq), Ev E (code x) (fun k : Fin F.G.f => x ^ (k.val + 1)) (table (sized (wd q))) c 100000 := by
  apply Exists.intro
  refine ⟨fun E x => ?_, ?_⟩
  · have h0 : Ev E (code x) () (fun _ s => s = pair (code x) (num 0)) (.pair .id (.num 0)) 3 := ⟨_, _, rfl, rfl, le_rfl⟩
    let I (i : ℕ) (s : Val) : Prop := s.fst = code (x ^ (i + 1)) ∧ ∀ j < i, s.snd.get (num j).path = code (x ^ (j + 1))
    have step (i) (hi : i < F.G.f) (s) (u : I i s) :=
      have a : Ev E (pair (pair (code x) (num i)) s) x (sized (wd q)) (.comp .fst .fst) 3 := ⟨_, _, rfl, ⟨rfl, Small.out x⟩, le_rfl⟩
      have b : Ev E (pair (pair (code x) (num i)) s) (x ^ (i + 1)) (sized (wd q)) (.comp .fst .snd) 3 := ⟨_, _, rfl, ⟨u.1, u.1 ▸ Small.out _⟩, le_rfl⟩
      have s₁ : i.size ≤ 6 := Nat.size_le.2 (by have := (small (F := F)).2.2.2.2.2; omega)
      have p : Ev E (pair (pair (code x) (num i)) s) () (fun _ t => t = s.snd.put (num i).path s.fst)
          (ap .put (.comp .snd .snd) (.pair (.comp .snd .fst) (.comp .fst .snd))) 30 :=
        ⟨_, _, rfl, rfl, by simp only [Val.fst, Val.snd, Val.size]; omega⟩
      (((inferInstance : Ev E (pair (pair (code x) (num i)) s) (x ^ (i + 1) * x) (sized _) _ _).two p).as (e' := ()) (r' := fun _ => I (i + 1))
        fun _ ⟨_, _, e, y, y'⟩ => by
          subst e y'
          refine ⟨y.1.trans (by rw [pow_succ x (i + 1)]), fun j hj => ?_⟩
          change (s.snd.put _ _).get _ = _
          rw [get_put]; split_ifs with e
          · rw [num.inj e, u.1]
          · exact u.2 j (by have : j ≠ i := fun x => e (x ▸ rfl); omega)).le (n := 2000) (by decide +kernel)
    exact (Ev.comp (c' := .snd) (m' := 1) (e := ()) (r := fun _ s => table (sized (wd q)) (fun k : Fin F.G.f => x ^ (k.val + 1)) s.snd)
      (Ev.upToBy (N := 42) I upF.ev h0 (by rintro _ rfl; exact ⟨by simp [Val.fst], fun _ h => absurd h (Nat.not_lt_zero _)⟩) step
        fun s u k => ⟨u.2 k k.2, by rw [show s.snd.get (code k).path = _ from u.2 k k.2]; exact Small.out _⟩) fun w u => ⟨_, _, rfl, u, le_rfl⟩).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
def mixed {n : ℕ} (p : Fin F.G.f → Fq) (b : Fin n → Fq) (k : Fin F.G.f → Fin n → Fq) : Fin n → Fq := fun i => b i + ∑ j, p j * k j i
theorem mix_ev {n N m : ℕ} {c} [∀ v, Up E v n N c m] {p : Fin F.G.f → Fq} {b : Fin n → Fq} {k : Fin F.G.f → Fin n → Fq} {u u' w} (hN : wd N ≤ 12)
    (h : table (sized (wd q)) p u) (h' : table (sized (wd q)) b u') (h'' : table (table (sized (wd q))) k w) :
    Ev E (pair u (pair u' w)) (mixed p b k) (table (sized (wd q))) (upToBy c (.num 0) (ap .put .snd (.pair (.comp .snd .fst) (.comp
      (ap .mod (ap .add (ap .get (.comp .fst (.comp .snd .fst)) .snd) (upToBy (.num F.G.f) (.num 0) (ap .mod (ap .add .snd (.comp
        (ap .mod (ap .mul (ap .get (.comp .fst (.comp .fst .fst)) .snd) (ap .get (ap .get (.comp .snd (.comp .snd (.comp .fst .fst))) .snd) (.comp .snd .fst))) (.num q)) .fst))
        (.num q)))) (.num q)) .fst)))) (N * (130000 + 4 * N.size) + m + 10) := by
  refine (evTable (N := N) (s := fun _ => sized (wd q)) (f := mixed p b k) (m := 129000) (h := fun i => ?_)).le (by
    have := Nat.mul_le_mul_left N (show 129000 + 2 * N.size + 11 + 2 * N.size + 17 ≤ 130000 + 4 * N.size by omega); omega)
  have x := Short.ev_at (⟨_, _, rfl, h', le_rfl⟩ : Ev E (pair (pair u (pair u' w)) i.w) b _ (.comp .fst (.comp .snd .fst)) 5) (ev_snd (sized_le hN i.ok))
  have y (j : Held (sized (wd 42) : Rep (Fin F.G.f))) :=
    have a := Short.ev_at (⟨_, _, rfl, h, le_rfl⟩ : Ev E (pair (pair (pair u (pair u' w)) i.w) j.w) p _ (.comp .fst (.comp .fst .fst)) 5) (ev_snd j.ok)
    have d := Short.ev_at (Short.ev_at (⟨_, _, rfl, h'', le_rfl⟩ : Ev E (pair (pair (pair u (pair u' w)) i.w) j.w) k _ (.comp .snd (.comp .snd (.comp .fst .fst))) 7)
      (ev_snd j.ok)) (Short.ev_sf (sized_le hN i.ok))
    (inferInstance : Ev E (pair (pair (pair u (pair u' w)) i.w) j.w) (p j.a * k j.a i.a) (sized _) _ _)
  have z := evSum (N := 42) (f := fun j => p j * k j i.a) (h := y)
  exact (inferInstance : Ev E (pair (pair u (pair u' w)) i.w) (b i.a + ∑ j, p j * k j i.a) (sized _) _ _).le (by decide +kernel)
theorem share_eq (c : Coins V.G) (l : Fin F.N) : c.share l = (mixed (F := F) (fun k => ((l.val + 1 : ℕ) : Fq) ^ (k.val + 1)) c.op fun k => (c.coef k).1,
    mixed (F := F) (fun k => ((l.val + 1 : ℕ) : Fq) ^ (k.val + 1)) (modq c.x.1) fun k => (c.coef k).2) :=
  Prod.ext (funext fun i => by simp [Coins.share, mixed, Prod.fst_sum, Finset.sum_apply]; rfl) (funext fun i => by simp [Coins.share, mixed, Prod.snd_sum, Finset.sum_apply]; rfl)
theorem party_size (l : Fin F.N) : (code l).size ≤ 8 := Nilas.size_nat (k := 7) (by have := l.2; have := (Roomy.out (F := F)).2.2.1; change l.val < F.N at *; omega)
abbrev half (F : Form) (s c : Code) : Code :=
  upToBy (.num F.G.f) (.num 0) (ap .put .snd (.pair (.comp .snd .fst) (.comp (.comp s (ap .get (.comp c .fst) .snd)) .fst)))
theorem parted {α β : Type} {r : Rep α} {r' : Rep β} {k : Fin F.G.f → α × β} {c m} (h : Ev E v k (table (both r r')) c m) :
    Ev E v (fun j => (k j).1) (table r) (half F .fst c) (42 * (m + 100) + 20) ∧ Ev E v (fun j => (k j).2) (table r') (half F .snd c) (42 * (m + 100) + 20) :=
  ⟨(evTable (N := 42) (s := fun _ => r) (f := fun j => (k j).1) (h := fun j => (Short.ev_at (Short.ev_up h) (ev_snd j.ok)).comp (c' := .fst) fun _ u =>
    ⟨_, _, rfl, u.1, le_rfl⟩)).le (by norm_num [wd_eq, size_log]; omega), (evTable (N := 42) (s := fun _ => r') (f := fun j => (k j).2) (h := fun j =>
    (Short.ev_at (Short.ev_up h) (ev_snd j.ok)).comp (c' := .snd) fun _ u => ⟨_, _, rfl, u.2, le_rfl⟩)).le (by norm_num [wd_eq, size_log]; omega)⟩
/-- The share of party l, on (the coins, the code of l). -/
theorem shareOf : Made 1500 fun c => ∀ E {V : View F} (k : Coins V.G) (l : Fin F.N) w, coin k w → Ev E (pair w (code l)) (k.share l) dealt c 170000000 := by
  apply Exists.intro
  refine ⟨fun E {V} k l w h => ?_, ?_⟩
  · have a : Ev E (pair w (code l)) l.val (sized 8) .snd 1 := ⟨_, _, rfl, ⟨rfl, party_size l⟩, le_rfl⟩
    have p := (inferInstance : Ev E (pair w (code l)) ((l.val + 1 : ℕ) : Fq) (sized _) _ _).comp fun _ u => u.1 ▸ (powers_made (F := F)).spec E _
    have co := parted (⟨_, _, rfl, h.2.2.2, le_rfl⟩ : Ev E (pair w (code l)) k.coef (table dealt) (.comp .snd (.comp .snd (.comp .snd .fst))) 7)
    have o : Ev E (pair w (code l)) k.op ops (.comp .fst (.comp .snd .fst)) 5 := ⟨_, _, rfl, h.2.1, le_rfl⟩
    have x : Ev E (pair w (code l)) (modq k.x.1) (vec 5) (.comp .fst (.comp .snd (.comp .snd .fst))) 7 := ⟨_, _, rfl, h.2.2.1, le_rfl⟩
    rw [share_eq]
    exact (Short.ev_both ((p.two (o.two co.1)).comp fun _ ⟨_, _, e, y, _, _, e', z, z'⟩ => e ▸ e' ▸ mix_ev (N := 17) (by decide +kernel) y z z')
      ((p.two (x.two co.2)).comp fun _ ⟨_, _, e, y, _, _, e', z, z'⟩ => e ▸ e' ▸ mix_ev (N := 5 * 256) (by decide +kernel) y z z')).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem storeDealt : Made 200 fun c => ∀ E (x : Dealt) w, dealt x w → Ev E w x asCode c 200000 :=
  ⟨_, fun E x w h => (Nilas.code_pair ((⟨_, _, rfl, h.1, le_rfl⟩ : Ev E w x.1 ops .fst 1).store (N := 17)) ((⟨_, _, rfl, h.2, le_rfl⟩ : Ev E w x.2 (vec 5) .snd 1).store (N := 5 * 256))).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
end Cost.Range
