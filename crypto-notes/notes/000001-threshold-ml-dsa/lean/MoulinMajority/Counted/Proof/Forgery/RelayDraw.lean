import MoulinMajority.Counted.Proof.Forgery.RelayHold
import MoulinMajority.Counted.Proof.Programs.FillPut
import MoulinMajority.Counted.Proof.Programs.RelayCall
import MoulinMajority.Counted.Proof.Programs.RelayDraw
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace MoulinMajority.Counted.Programs.Relay.Whole
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open MoulinMajority.Counted.Programs.Safe MoulinMajority.Safe
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α Q : Type} {R : Q → Type} {E : Library} {δ : ℝ≥0∞} {J : Port Q R} {v w : Val} {c c' c'' c₃ : Code}
  {a : Past} {b j n m m' m'' m₃ : ℕ} {t : Shelf G}

theorem ev_spot {d : ℕ} {y : String × List Bytes} (h : Ev E v d hid c m) (h' : Ev E v y (Cost.both named (many (sized 98) 4)) c' m') :
    Ev E v ((d, label y.1, encode y.2) : Key) (fun x u => sized (2 ^ 10) x u ∧ Short x) (.comp spot_made.code (.pair c c'))
      (m + m' + 1 + 2 ^ 19 + 1) := by
  obtain ⟨_, _, -, g, -⟩ := h'.out
  obtain ⟨_, _, -, g', -⟩ := (label_made.spec E _ _ g.1).out
  have := (sized_pack.1 g').2
  refine (Relay.ev_spot h h').as fun u p => ⟨p, by change (label y.1).length ≤ 24; omega, ?_⟩
  have := ((sized_pack (y := encode y.2) (a := 2 ^ 10)).1 ⟨rfl, (le_pair (le_pair (p.1 ▸ p.2)).2).2⟩).2
  change (encode y.2).length ≤ 3100; omega
theorem fixDraws_made : Made 13000 fun g => ∀ (G : Setup) (E : Library) δ f a j n (t : Shelf G) (c : ℕ) (x : StreamId) d w u y z,
    shelf a j n t w → hid c u → sized 52 x y → under x.2.1 d z →
    Cost.Ex E δ (near true (2 ^ 15) f) (pair (pair (pair w u) y) z) (t.fix c (.draws x d)) (shelf a j (n + 1)) g (38090000000 + f) := by
  apply Exists.intro; refine ⟨fun G E δ f a j n t c x d w u y z h₀ h₁ h₂ h₃ => ?_, ?_⟩
  · have : Has _ t w := ⟨h₀⟩; have : Has _ c u := ⟨h₁⟩; have : Has _ x y := ⟨h₂⟩; have : Has _ d z := ⟨h₃.1⟩
    have up {u} (g : shelf a j n t u) : shelf a j (n + 1) t u := g.mono le_rfl le_rfl (by omega) g.2.2.2.1
    apply exLe
    · apply Ex.caseOption (fun o : Option (String × List Bytes) => o.elim (pure t) fun y => let p : Key := (c, label y.1, encode y.2)
        if t.held p = none then (fun u => (t.tell (2, p) d).hold p (u.fill (modulus x.2.1) d)) <$> Shelf.cell (2, p) else pure t) inferInstance
      · exact exPure (evAs t fun _ => up)
      · intro s
        apply Ex.once (fun p : Key => if t.held p = none then (fun u => (t.tell (2, p) d).hold p (u.fill (modulus x.2.1) d)) <$>
          Shelf.cell (2, p) else pure t) (ev_spot inferInstance inferInstance)
        intro p
        have : Has (sized (2 ^ 10)) p.a p.w := ⟨p.ok.1⟩
        apply exIte inferInstance
        · intro _
          apply exMap (r := stream) (ex_cell (ev_two inferInstance) (by decide))
          exact fun s => ev_hold (ev_tell inferInstance (ev_two inferInstance) inferInstance) evCode
            (ev_filled (ev_snd s.ok) Ev.wantCode inferInstance h₃.2) p.ok.2
        · exact fun _ => exPure (evAs t fun _ => up)
    · generalize q0 : (23600000100 : ℕ) = y0; generalize q1 : (14480000000 : ℕ) = y1; generalize q2 : (38090000000 : ℕ) = y2
      norm_num [wd_eq, size_lit]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem ev_holdAll {d : ℕ} {y : List Bytes} {s : Fin 8 → Stream} (h : Ev E v t (shelf a j n) c m) (h' : Ev E v d hid c' m')
    (h'' : Ev E v (encode y) (sized 24576) c'' m'') (h₃ : Ev E v s (table stream) c₃ m₃) :
    Ev E v (t.holdAll d y s) (shelf a j (n + 8)) (.comp holdAll_made.code (.pair (.pair (.pair c c') c'') c₃))
      (m + m' + 1 + m'' + 1 + m₃ + 1 + 115900000000 + 1) :=
  (((h.two h').two h'').two h₃).comp fun _ ⟨_, _, e₃, ⟨_, _, e₂, ⟨_, _, e₁, g₀, g₁⟩, g₂⟩, g₃⟩ =>
    e₃ ▸ e₂ ▸ e₁ ▸ holdAll_made.spec G E a j n t d y s _ _ _ _ g₀ g₁ g₂ g₃
theorem fixDith_made : Made 20000 fun g => ∀ (G : Setup) (E : Library) [Dice E] [Flips E] δ (J : Port _ Even)
    a j n (t : Shelf G) (c : ℕ) (y : List Bytes) r d w u u₁ u₂ u₃, shelf a j n t w → hid c u → sized (2 ^ 12) y u₁ → thin r u₂ → pairs 70 d u₃ →
    Cost.Ex E δ J (pair (pair (pair (pair w u) u₁) u₂) u₃) (t.fix c (.dither y r d)) (shelf a j (n + 8)) g 163200000000 := by
  apply Exists.intro; refine ⟨fun G E _ _ δ J a j n t c y r d w u u₁ u₂ u₃ h₀ h h₁ h₂ h₃ => ?_, ?_⟩
  · have : Has _ t w := ⟨h₀⟩; have : Has _ c u := ⟨h⟩; have : Has _ y u₁ := ⟨h₁⟩; have : Has _ r u₂ := ⟨h₂⟩; have : Has _ d u₃ := ⟨h₃⟩
    have (v : Val) {c m} [h : Ev E v t (shelf a j n) c m] := ev_back (h := h)
    have (v : Val) {c m} [h : Ev E v y (sized (2 ^ 12)) c m] : Ev E v (encode y) (sized 24576) _ _ := ev_encode h
    simp only [Shelf.fix, dither_key]
    apply exLe
    · apply exIte inferInstance
      · intro _
        apply exMap inferInstance
        exact fun s => ev_holdAll inferInstance inferInstance Ev.want ((ev_snd s.ok).as fun _ g => g.1)
      · exact fun _ => exPure (evAs t fun _ g => g.mono le_rfl le_rfl (by omega) g.2.2.2.1)
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
abbrev dithered (x : Disclosure) : Bool := x matches .dither ..
theorem fix_made : Made 33500 fun g => ∀ (G : Setup) (E : Library) [Dice E] [Flips E] δ f a j n (t : Shelf G) (c : ℕ) (x : Disclosure) w u z,
    shelf a j n t w → hid c u → fix x z → Cost.Ex E δ (near true (2 ^ 15) f) (pair (pair w u) z) (t.fix c x)
      (shelf a j (n + if dithered x then 8 else 1)) g (38090000100 + f + if dithered x then 125200000000 else 0) := by
  refine ⟨Cost.pick (.comp .fst .snd) [.comp fixDraws_made.code (.pair (.pair .fst (.comp (placeCode 1) .snd)) (.comp (placeCode 2) .snd)),
    .comp fixDith_made.code (.pair (.pair (.pair .fst (.comp (placeCode 1) .snd)) (.comp (placeCode 2) .snd)) (.comp (placeCode 3) .snd))] 0,
    fun G E _ _ δ f a j n t c x w u z h h' h'' => ?_, Sized.out.trans (by decide +kernel)⟩
  rcases x with ⟨x, d⟩ | ⟨y, r, d⟩
  · obtain ⟨z, rfl, g⟩ := h''
    exact exLe (Ex.pick (k := 0) (m := 3) rfl rfl ((fixDraws_made.spec G E δ f a j n t c x d w u _ z h h' ⟨rfl, Small.out x⟩ g).after (k := 15) rfl))
      (by simp only [Nat.size_zero]; omega)
  · obtain ⟨u₁, u₂, u₃, rfl, g₁, g₂, g₃⟩ := h''
    exact exLe (Ex.pick (k := 1) (m := 3) rfl rfl ((fixDith_made.spec G E δ _ a j n t c y r d w u _ _ _ h h' g₁ g₂ g₃).after (k := 25) rfl))
      (by simp only [Nat.size_one, dithered, if_true]; omega)
theorem ex_fold {β : Type} {f : β → α → Prog Q R β} {x : β} {l : List α} {r : Cost.Rep α} {k e : ℕ} (P : α → Bool) (I : List α → Cost.Rep β)
    (h : Ev E v l (many r k) c m) (h' : Ev E v x (I l) c' m') (step : ∀ (z : Held r) o, z.a :: o <:+ l → ∀ y : Held (I (z.a :: o)),
      Cost.Ex E δ J (pair (pair v y.w) z.w) (f y.a z.a) (I o) c'' (m'' + if P z.a then e else 0)) :
    Cost.Ex E δ J v (l.foldlM f x) (I []) (foldCode c c' c'') (m + m' + k * (m'' + k.size + 23) + l.countP P * e + 16) := by
  obtain ⟨x, y, m, e₁, h1, h4, h5⟩ := evTwice h h'
  refine ⟨?_⟩
  rw [foldlM_rounds, run, run, run, run, e₁]
  change Sim _ _ _ _ (Prog.bind (Prog.bind (Cost.again _ x.rounds (pair v (pair x y))) _) _)
  rw [h1.2.1]
  refine ((Sim.again (r' := fun b w => I [] b w.snd.snd) (left := fun i s => i * (m'' + k.size + 23) + s.1.countP P * e + 1)
    (S := fun i s w => s.1 <:+ l ∧ s.1.length = i ∧ w.fst = v ∧ many r k s.1 w.snd.fst ∧ I s.1 s.2 w.snd.snd)
    (fun s w h => ⟨List.length_eq_zero_iff.1 h.2.1 ▸ h.2.2.2.2, by omega⟩) ?_ _ _ _ ⟨List.suffix_rfl, rfl, rfl, h1, h4⟩).right' _).right _ ?_
  · rintro i ⟨_ | ⟨a, l'⟩, b⟩ w ⟨g1, g2, rfl, g4, g5⟩
    · cases g2
    obtain ⟨u, t, q, g6, g7⟩ := g4.split
    have := step ⟨a, w.snd.fst.fst, by rw [q]; exact g6⟩ l' g1 ⟨b, _, g5⟩
    refine ((((this.out.maps (fun b => Sum.inl (l', b)) _).right' _).right' _).right' _).mono ?_
    rintro _ _ g ⟨_, ⟨_, ⟨_, ⟨b', z, ⟨k1, k2⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    have := Nat.size_le_size (g2.ge.trans (g1.length_le.trans h1.1))
    refine ⟨by simp [Val.fst], ⟨(List.suffix_cons a l').trans g1, by simpa using g2, rfl, by change many r k l' w.snd.fst.snd; rw [q]; exact g7, k1⟩, ?_⟩
    simp only [Nat.size_one, Nat.succ_mul, List.countP_cons, Nat.add_mul] at *
    split_ifs at * <;> omega
  · rintro b _ g ⟨z, ⟨k1, k2⟩, rfl⟩
    have := Nat.mul_le_mul_right (m'' + k.size + 23) h1.1
    exact ⟨k1, by simp only at *; omega⟩
end MoulinMajority.Counted.Programs.Relay.Whole
